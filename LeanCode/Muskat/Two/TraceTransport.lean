module

public import Muskat.Two.TraceLayer

@[expose] public section

/-! Identification of the vertical boundary trace in the transport flux. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def lowerCutoff (f : ℝ → ℝ) (N : ℝ) (z : ℂ) : ℝ :=
  Real.smoothTransition (N*(f z.re-z.im))

theorem lowerCutoff_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (N : ℝ) :
    ContDiff ℝ ∞ (lowerCutoff f N) := by
  apply Real.smoothTransition.contDiff.comp
  exact contDiff_const.mul ((hf.comp Complex.reCLM.contDiff).sub Complex.imCLM.contDiff)

theorem lowerCutoff_vertical {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (N : ℝ) (z : ℂ) :
    spatialD Complex.I (lowerCutoff f N) z = -(N*transitionDensity (N*(f z.re-z.im))) := by
  let l (s : ℝ) := z+s • Complex.I
  have hd : HasDerivAt l Complex.I 0 := by
    simpa [l] using ((hasDerivAt_id (0:ℝ)).smul_const Complex.I).const_add z
  have h := ((lowerCutoff_smooth hf N).differentiable (by simp) (l 0)).hasFDerivAt.comp_hasDerivAt 0 hd
  have he (s : ℝ) : lowerCutoff f N (l s) = Real.smoothTransition (N*(f z.re-(z.im+s))) := by
    simp [lowerCutoff,l,Complex.real_smul]
  have harg : HasDerivAt (fun s => N*(f z.re-(z.im+s))) (-N) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).const_add z.im).const_sub (f z.re)).const_mul N
  have hh := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide)
    (N*(f z.re-(z.im+0)))).hasDerivAt.comp 0 harg
  have hφ : lowerCutoff f N ∘ l = Real.smoothTransition ∘ fun s => N*(f z.re-(z.im+s)) := funext he
  rw [hφ] at h
  simpa only [l,zero_smul,add_zero,spatialD,transitionDensity,mul_neg,neg_mul,mul_comm (deriv _ _)] using h.unique hh

theorem cutoff_integral_tendsto {g : ℝ → ℝ} (hg : Continuous g) {f : ℕ → ℝ → ℝ}
    (hf : ∀ n, Continuous (f n)) (ht : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {A : ℂ → ℝ} (hA : Integrable A) :
    Tendsto (fun n : ℕ => ∫ z, A z * lowerCutoff (f n) (n+1 : ℝ) z) atTop (𝓝 (∫ z in below g, A z)) := by
  rw [← integral_indicator (isOpen_below hg).measurableSet]
  have hm (n : ℕ) : Continuous (lowerCutoff (f n) (n+1 : ℝ)) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul
      (((hf n).comp Complex.continuous_re).sub Complex.continuous_im))
  apply tendsto_integral_of_dominated_convergence (fun z => ‖A z‖)
    (fun n => hA.aestronglyMeasurable.mul (hm n).aestronglyMeasurable) hA.norm
  · intro n
    apply Eventually.of_forall
    intro z
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (lowerCutoff _ _ _),lowerCutoff,abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_right (norm_nonneg _) (Real.smoothTransition.le_one _)
  · have hn : ∀ᵐ z : ℂ, z.im ≠ g z.re := by simpa [ae_iff] using volume_graph_zero hg.measurable
    filter_upwards [hn] with z hz
    apply tendsto_const_nhds.congr'
    rcases lt_or_gt_of_ne hz with hz | hz
    · have hε : Tendsto (fun n : ℕ => 1/(n+1 : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hd := (ht z.re).sub hε
      simp only [sub_zero] at hd
      filter_upwards [hd.eventually_const_lt hz] with n hh
      have hp : (0:ℝ) < n+1 := by positivity
      have hN : 1 ≤ (n+1:ℝ)*(f n z.re-z.im) := by
        have h₁ : 1/(n+1:ℝ) < f n z.re-z.im := by linarith
        have h₂ := (div_lt_iff₀ hp).mp h₁
        linarith
      simp [below,hz,lowerCutoff,Real.smoothTransition.one_of_one_le hN]
    · filter_upwards [(ht z.re).eventually_lt_const hz] with n hn
      have hN : (n+1:ℝ)*(f n z.re-z.im) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hn.le)
      simp [below,hz.not_gt,lowerCutoff,Real.smoothTransition.zero_of_nonpos hN]

/-- The two distributional pairings for a physical stream and its velocity. -/
def IsPhysicalStream (u : ℂ → ℂ) (w : ℂ → ℝ) :=
  ∀ {φ : ℂ → ℝ}, IsTestOn univ φ →
    (∫ z, (u z).re*φ z) = ∫ z,w z*spatialD Complex.I φ z ∧
    (∫ z, (u z).im*φ z) = -(∫ z,w z*spatialD 1 φ z)

/-- Integrating the horizontal velocity on a subgraph is vertical integration
by parts of the selected stream, with its continuous value on the graph as
the boundary term. The graph need only be Lipschitz. -/
theorem verticalTrace_of_stream {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    {w : ℂ → ℝ} (hw : Continuous w) (hstream : IsPhysicalStream (S.u t) w) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    let g := S.f t
    (∫ z in below g, (S.u t z).re * φ z) =
      (∫ z in below g, w z * spatialD Complex.I φ z) - ∫ x : ℝ, w ⟨x,g x⟩ * φ ⟨x,g x⟩ := by
  let g := S.f t
  let R (n : ℕ) : ℝ := n+1
  obtain ⟨L,hL⟩ := S.lipschitz
  have hg := (hL _ ht).continuous
  have hu : LocallyIntegrable (fun z => (S.u t z).re) := component_locallyIntegrable S ht Complex.reCLM
  have hR (n : ℕ) : 0 < R n := by dsimp [R]; positivity
  choose f hf herr using (fun n : ℕ => (hL t ht).uniformContinuous.exists_contDiff_dist_le (one_div_pos.mpr (hR n)))
  have htend (x) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun n => (herr n x).le)
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hh (n : ℕ) : IsTestOn univ (fun z => φ z * lowerCutoff (f n) (R n) z) :=
    ⟨hφ.1.mul (lowerCutoff_smooth (hf n) _),hφ.2.1.mul_right,subset_univ _⟩
  let D := spatialD Complex.I φ
  have hD := spatialD_test hφ Complex.I
  have hleft := cutoff_integral_tendsto hg (fun n => (hf n).continuous) htend
    (A := fun z => (S.u t z).re * φ z) (hu.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1)
  have hbulk := cutoff_integral_tendsto hg (fun n => (hf n).continuous) htend (A := fun z => w z*D z)
    ((hw.mul hD.1.continuous).integrable_of_hasCompactSupport hD.2.1.mul_left)
  have htrace := verticalLayer_tendsto (hw.mul hφ.1.continuous) hφ.2.1.mul_left
    (fun n => (hf n).continuous) htend
  apply tendsto_nhds_unique hleft
  apply (hbulk.sub htrace).congr
  intro n
  let U := lowerCutoff (f n) (R n)
  have hcU := (lowerCutoff_smooth (hf n) (R n)).continuous
  have he := (hstream (hh n)).1
  have hder (z : ℂ) : spatialD Complex.I (fun y => φ y * U y) z =
      D z*U z - φ z*(R n * transitionDensity (R n*(f n z.re-z.im))) := by
    change fderiv ℝ (φ*U) z Complex.I = _
    have hU : DifferentiableAt ℝ U z := (lowerCutoff_smooth (hf n) (R n)).differentiable (by simp) z
    rw [fderiv_mul (hφ.1.differentiable (by simp) z) hU]
    simp only [add_apply,smul_apply,smul_eq_mul]
    change φ z * spatialD Complex.I U z + U z * D z = _
    rw [lowerCutoff_vertical (hf n)]
    ring
  have hb : Integrable (fun z => w z * D z * U z) :=
    ((hw.mul hD.1.continuous).mul hcU).integrable_of_hasCompactSupport hD.2.1.mul_left.mul_right
  have hbnd : Integrable (fun z => w z*φ z*(R n*transitionDensity (R n*(f n z.re-z.im)))) := by
    apply Continuous.integrable_of_hasCompactSupport _ hφ.2.1.mul_left.mul_right
    exact (hw.mul hφ.1.continuous).mul (continuous_const.mul (transitionDensity_continuous.comp
      (continuous_const.mul (((hf n).continuous.comp Complex.continuous_re).sub Complex.continuous_im))))
  change (∫ z, w z*D z*U z) - (∫ z, w z*φ z*(R n*transitionDensity (R n*(f n z.re-z.im)))) =
    ∫ z, (S.u t z).re*φ z*U z
  rw [← integral_sub hb hbnd]
  symm
  calc
    _ = ∫ z, (S.u t z).re * (φ z * U z) := by simp only [mul_assoc]
    _ = ∫ z, w z * spatialD Complex.I (fun y => φ y * U y) z := he
    _ = _ := by simp only [hder,mul_sub,mul_assoc]

theorem verticalTrace {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (hμ : S.μLower = S.μUpper) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    let g := S.f t
    let w := correctedStream (equalStreamCoeff S) g
    (∫ z in below g, (S.u t z).re * φ z) =
      (∫ z in below g, w z * spatialD Complex.I φ z) - ∫ x : ℝ, w ⟨x,g x⟩ * φ ⟨x,g x⟩ :=
  verticalTrace_of_stream S ht ((continuous_correctedStream S _).comp
    ((continuous_const (y := (⟨t,ht⟩ : I))).prodMk continuous_id)) (fun h => equalSelection S ht hμ h) hφ

end Muskat.Two
