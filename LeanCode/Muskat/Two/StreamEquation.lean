module

public import Muskat.Two.FundamentalSolution
public import Muskat.Two.StreamScaling
public import Muskat.Analysis.WeakAlgebra

@[expose] public section

/-! The selected logarithmic potential solves its whole-plane Poisson
equation. The integrability proof retains the subtractions at infinity
until the two integrations have been exchanged. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff Laplacian

namespace Muskat.Two

theorem test_translate {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (ζ : ℂ) :
    IsTestOn univ (fun z => φ (z+ζ)) :=
  ⟨hφ.1.comp (contDiff_id.add contDiff_const),hφ.2.1.comp_homeomorph (Homeomorph.addRight ζ),
    subset_univ _⟩

theorem laplacian_translate (φ : ℂ → ℝ) (ζ z : ℂ) :
    (Δ (fun u => φ (u+ζ))) z = (Δ φ) (z+ζ) := by
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_comp_add_right']

theorem test_integral_laplacian_zero {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) : (∫ z, (Δ φ) z) = 0 := by
  have hh (v : ℂ) := spatialD_test (spatialD_test hφ v) v
  have hi (v : ℂ) := (hh v).1.continuous.integrable_of_hasCompactSupport (μ := volume) (hh v).2.1
  simp only [laplacian_eq_spatialD ((hφ.1.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt),
    integral_add (hi 1) (hi Complex.I),integral_partial_zero (spatialD_test hφ _),add_zero]

theorem centered_logKernel_weakLaplacian {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (ζ : ℂ) :
    (∫ z, (logKernel (z-ζ)-logKernel (-ζ)) * (Δ φ) z) = -(2*Real.pi)*spatialD 1 φ ζ := by
  obtain ⟨hc,hk⟩ := test_laplacian_regular hφ
  have hki : LocallyIntegrable (fun z : ℂ => logKernel (z-ζ)) := by
    rw [locallyIntegrable_iff]
    intro K hK
    change IntegrableOn (logKernel ∘ (fun z : ℂ => z+(-ζ))) K
    apply ((measurePreserving_add_right volume (-ζ)).integrableOn_image
      (Homeomorph.addRight (-ζ)).measurableEmbedding (f := logKernel) (s := K)).mp
    exact locallyIntegrable_logKernel.integrableOn_isCompact (hK.image (continuous_id.add continuous_const))
  have hi : Integrable (fun z => logKernel (z-ζ) * (Δ φ) z) :=
    hki.integrable_smul_right_of_hasCompactSupport hc hk
  simp_rw [sub_mul]
  rw [integral_sub hi ((hc.integrable_of_hasCompactSupport hk).const_mul _),
    integral_const_mul,test_integral_laplacian_zero hφ,mul_zero,sub_zero]
  let F (z : ℂ) := logKernel (z-ζ) * (Δ φ) z
  change (∫ z, F z) = _
  rw [← integral_add_right_eq_self F ζ]
  have h := logKernel_weakLaplacian (test_translate hφ ζ)
  simpa only [F,add_sub_cancel_right,laplacian_translate,spatialD,fderiv_comp_add_right,zero_add] using h

/-- The subtracted kernel integrated against a bounded strip source has an
L¹ majorant depending continuously on the observation point. -/
theorem integral_norm_kernelDifference_le {g : ℝ → ℝ} {H : ℝ}
    (hg : Continuous g) (hH : ∀ x, |g x| ≤ H) (z : ℂ) :
    (∫ ζ, ‖stripSource g ζ * (logKernel (z-ζ) - logKernel (-ζ))‖) ≤
      ‖(integrable_kernelBracket z).toL1 (kernelBracket z)‖ + ‖z‖*(∫ ζ, ‖driftDensity g ζ‖) := by
  have hd := integrable_driftDensity hg hH
  rw [L1.norm_of_fun_eq_integral_norm,← integral_const_mul,
    ← integral_add (integrable_kernelBracket z).norm (hd.norm.const_mul _)]
  apply integral_mono (integrable_kernelDifference hg hH z).norm ((integrable_kernelBracket z).norm.add
    (hd.norm.const_mul _))
  intro ζ
  dsimp only [Pi.add_apply]
  rw [drift_subtraction]
  apply (norm_sub_le ..).trans
  apply add_le_add
  · rw [norm_mul,Real.norm_eq_abs (stripSource _ ζ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_stripSource_le _ _)
  · simpa only [norm_mul,Real.norm_eq_abs] using Complex.abs_re_le_norm (z*driftDensity g ζ)

/-- In the weak Laplacian identity, the two phase indicators are tested
against the first derivative of the test with the physical coefficient 2πc. -/
theorem correctedStream_weakLaplacian {g : ℝ → ℝ} {H : ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (c : ℝ) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    (∫ z, correctedStream c g z * (Δ φ) z) = (2*Real.pi*c) * ∫ ζ, stripSource g ζ * spatialD 1 φ ζ := by
  let ψ := Δ φ
  let K (z ζ : ℂ) := stripSource g ζ * (logKernel (z-ζ)-logKernel (-ζ))
  let F (w : ℂ × ℂ) := K w.1 w.2 * ψ w.1
  obtain ⟨hc,hk⟩ := test_laplacian_regular hφ
  have hm : Measurable F := by
    have hs : Measurable (fun z : ℂ => logKernel z) := by unfold logKernel; fun_prop
    exact (((measurable_stripSource hg).comp measurable_snd).mul
      ((hs.comp (measurable_fst.sub measurable_snd)).sub (hs.comp measurable_snd.neg))).mul
      (hc.measurable.comp measurable_fst)
  let B (z : ℂ) := ‖(integrable_kernelBracket z).toL1 (kernelBracket z)‖ + ‖z‖*(∫ ζ, ‖driftDensity g ζ‖)
  have hB : Continuous B := continuous_kernelBracketL1.norm.add (continuous_norm.mul continuous_const)
  have hbil : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff hm.aestronglyMeasurable).mpr
    constructor
    · exact .of_forall fun z => (integrable_kernelDifference hg hH z).mul_const (ψ z)
    · have hcont : Continuous (fun z => B z * ‖ψ z‖) := hB.mul hc.norm
      have htest := hcont.integrable_of_hasCompactSupport (μ := volume) (hk.norm.mul_left)
      apply htest.mono' hm.aestronglyMeasurable.norm.integral_prod_right'
      filter_upwards with z
      have hi : Integrable (fun ζ => K z ζ) := integrable_kernelDifference hg hH z
      rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
      simp only [F,norm_mul,integral_mul_const]
      exact mul_le_mul_of_nonneg_right (integral_norm_kernelDifference_le hg hH z) (norm_nonneg _)
  have hleft (z : ℂ) : correctedStream c g z * ψ z = -c*(∫ ζ, F (z,ζ)) := by
    rw [correctedStream_eq hg hH]
    simp only [F,integral_mul_const,K]
    ring
  have hright (ζ : ℂ) : (∫ z, F (z,ζ)) = stripSource g ζ * (-(2*Real.pi)*spatialD 1 φ ζ) := by
    simp only [F,K,mul_assoc,integral_const_mul,ψ,centered_logKernel_weakLaplacian hφ]
  change (∫ z, correctedStream c g z * ψ z) = _
  simp_rw [hleft]
  rw [integral_const_mul,← integral_prod F hbil,integral_prod_symm F hbil]
  simp_rw [hright,show ∀ ζ, stripSource g ζ * (-(2*Real.pi)*spatialD 1 φ ζ) =
    -(2*Real.pi)*(stripSource g ζ*spatialD 1 φ ζ) by intro ζ; ring]
  rw [integral_const_mul]
  ring

/-- A horizontal half-plane annihilates the horizontal derivative of every
compact spatial test. The cancellation holds along each complete horizontal line. -/
theorem flat_integral_horizontal {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    (∫ ζ in below (fun _ => 0), spatialD 1 φ ζ) = 0 := by
  let D := below fun _ => 0
  have hm : MeasurableSet D := (isOpen_below continuous_const).measurableSet
  let F (xy : ℝ × ℝ) := D.indicator (spatialD 1 φ) (Complex.measurableEquivRealProd.symm xy)
  have hd := spatialD_test hφ 1
  have hi := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
  have hF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr (hi.indicator hm)
  rw [← integral_indicator hm]
  have he : (∫ ζ, D.indicator (spatialD 1 φ) ζ) = ∫ w, F w ∂volume.prod volume := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding _).symm
  rw [he,integral_prod_symm F hF]
  apply integral_eq_zero_of_ae
  obtain ⟨R,hR,hs⟩ := hφ.2.1.isBounded.exists_pos_norm_lt
  filter_upwards [hF.prod_left_ae] with y hy
  by_cases hh : y < 0
  · have hxy (x : ℝ) : F (x,y) = spatialD 1 φ ⟨x,y⟩ := if_pos hh
    simp_rw [hxy] at hy ⊢
    let l (x : ℝ) : ℂ := ⟨x,y⟩
    have hl (x : ℝ) : HasDerivAt l 1 x := by
      have heq : l = (fun x : ℝ => (x:ℂ)+((y:ℂ)*Complex.I)) := by
        funext x; exact (Complex.re_add_im (⟨x,y⟩ : ℂ)).symm
      rw [heq]
      exact Complex.ofRealCLM.hasDerivAt.add_const _
    have hp (x : ℝ) : HasDerivAt (φ ∘ l) (spatialD 1 φ (l x)) x :=
      (hφ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt x (hl x)
    have hzero (x : ℝ) (hx : R ≤ |x|) : φ (l x) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hz => (hs _ hz).not_ge (hx.trans (Complex.abs_re_le_norm (l x))))
    have hb : Tendsto (φ ∘ l) atBot (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_le_atBot (-R)] with x hx
      exact (hzero x (by linarith [neg_le_abs x])).symm)
    have ht : Tendsto (φ ∘ l) atTop (𝓝 0) := tendsto_const_nhds.congr' (by
      filter_upwards [eventually_ge_atTop R] with x hx
      exact (hzero x (hx.trans (le_abs_self x))).symm)
    simpa using integral_of_hasDerivAt_of_tendsto hp hy hb ht
  · have hxy (x : ℝ) : F (x,y) = 0 := if_neg hh
    simp_rw [hxy]
    simp

theorem correctedStream_phaseEquation {g : ℝ → ℝ} {H : ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (c : ℝ) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    (∫ z, correctedStream c g z * (Δ φ) z) = (2*Real.pi*c) * ∫ ζ in below g, spatialD 1 φ ζ := by
  rw [correctedStream_weakLaplacian hg hH c hφ]
  congr 1
  have hd := spatialD_test hφ 1
  have hi := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
  have hm := (isOpen_below hg).measurableSet
  have h0 := (isOpen_below (g := fun _ => 0) continuous_const).measurableSet
  have he (z : ℂ) : stripSource g z * spatialD 1 φ z =
      (below g).indicator (spatialD 1 φ) z - (below (fun _ => 0)).indicator (spatialD 1 φ) z := by
    by_cases hz : z ∈ below g <;> by_cases hz' : z ∈ below (fun _ => 0) <;> simp [stripSource,hz,hz']
  simp_rw [he]
  rw [integral_sub (hi.indicator hm) (hi.indicator h0),integral_indicator hm,integral_indicator h0,
    flat_integral_horizontal hφ,sub_zero]

end Muskat.Two
