module

public import Muskat.Analysis.RectangleGreen
public import Muskat.Analysis.SmoothClip

@[expose] public section

/-! Compact exterior Green tests for a positive phase with a classical Poisson equation. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate Laplacian

namespace Muskat.Proof

def phaseClip (τ x : ℝ) := τ*transitionPrimitive (x/τ-1)

theorem phaseClip_deriv {τ : ℝ} (hτ : 0 < τ) (x : ℝ) :
    HasDerivAt (phaseClip τ) (smoothTransition (x/τ-1)) x := by
  have H := ((transitionPrimitive_deriv (x/τ-1)).comp x (((hasDerivAt_id x).div_const τ).sub_const 1)).const_mul τ
  convert H using 1 <;> first | rfl | field_simp

theorem phaseClip_smooth (τ : ℝ) : ContDiff ℝ ∞ (phaseClip τ) :=
  contDiff_const.mul (transitionPrimitive_smooth.comp ((contDiff_id.div_const τ).sub contDiff_const))

theorem phaseClip_zero {τ x : ℝ} (hτ : 0 < τ) (hx : x ≤ τ) : phaseClip τ x = 0 := by
  rw [phaseClip,transitionPrimitive_zero (sub_nonpos.mpr ((div_le_one hτ).mpr hx)),mul_zero]

theorem phaseClip_bounds {τ : ℝ} (hτ : 0 < τ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ phaseClip τ x ∧ phaseClip τ x ≤ x*smoothTransition (x/τ-1) := by
  refine ⟨mul_nonneg hτ.le (transitionPrimitive_nonneg _),?_⟩
  rcases le_or_gt x τ with h | h
  · rw [phaseClip_zero hτ h]; exact mul_nonneg hx (smoothTransition.nonneg _)
  let t := x/τ-1
  have ht : 0 ≤ t := sub_nonneg.mpr ((one_le_div hτ).mpr h.le)
  have H : transitionPrimitive t ≤ t*smoothTransition t := by
    calc
      _ ≤ ∫ s in 0..t, smoothTransition t := intervalIntegral.integral_mono_on ht
        (smoothTransition.continuous.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _)
        (fun s hs => smoothTransition.monotone hs.2)
      _ = _ := by simp
  have hτt : τ*t = x-τ := by dsimp [t]; field_simp
  calc
    _ ≤ τ*(t*smoothTransition t) := mul_le_mul_of_nonneg_left H hτ.le
    _ ≤ _ := by rw [←mul_assoc,hτt]; exact mul_le_mul_of_nonneg_right (by linarith) (smoothTransition.nonneg _)

theorem phaseClip_limit {x : ℝ} (hx : 0 ≤ x) :
    Tendsto (fun τ : ℝ => phaseClip τ x) (𝓝[>] 0) (𝓝 x) := by
  have lower (τ : ℝ) (hτ : 0 < τ) : x-2*τ ≤ phaseClip τ x := by
    by_cases h : x ≤ 2*τ
    · linarith [(phaseClip_bounds hτ hx).1]
    let t := x/τ-1
    have ht : 1 ≤ t := by dsimp [t]; have := (lt_div_iff₀ hτ).mpr (lt_of_not_ge h); linarith
    have hilo : t-1 ≤ transitionPrimitive t := by
      unfold transitionPrimitive
      rw [←intervalIntegral.integral_add_adjacent_intervals (b := 1) (smoothTransition.continuous.intervalIntegrable _ _)
        (smoothTransition.continuous.intervalIntegrable _ _)]
      have hI : (∫ s in 1..t, smoothTransition s) = t-1 := by
        calc
          _ = ∫ s in 1..t, (1:ℝ) := intervalIntegral.integral_congr (fun s hs =>
            smoothTransition.one_of_one_le (by rw [uIcc_of_le ht] at hs; exact hs.1))
          _ = _ := by simp
      rw [hI]; have H := transitionPrimitive_nonneg 1; unfold transitionPrimitive at H; linarith
    calc
      x-2*τ = τ*(t-1) := by dsimp [t]; field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hilo hτ.le
  have hl : Tendsto (fun τ : ℝ => x-2*τ) (𝓝[>] 0) (𝓝 x) := by
    have h : Continuous (fun τ : ℝ => x-2*τ) := by fun_prop
    simpa [ContinuousWithinAt] using (h.continuousAt (x := 0)).continuousWithinAt (s := Ioi 0)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl tendsto_const_nhds
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with τ h; exact lower τ h
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with τ h
    exact (phaseClip_bounds h hx).2.trans (mul_le_of_le_one_right hx (smoothTransition.le_one _))

def phaseFluxDensity (F : ℂ → ℂ) (V : ℂ → ℝ) (q : ℂ → ℝ) (τ : ℝ) (z : ℂ) :=
  let v := V (F z)
  q z^2*(smoothTransition (v/τ-1)*chartJacobian F z*gradientPair V V (F z) +
    phaseClip τ v*chartJacobian F z) +
  2*q z*phaseClip τ v * (fderiv ℝ q z 1*fluxX F V z + fderiv ℝ q z Complex.I*fluxY F V z)

theorem clipped_fields {F : ℂ → ℂ} {V q : ℂ → ℝ} {τ : ℝ} (hτ : 0 < τ) {z : ℂ}
    (hc : ContinuousAt (V ∘ F) z) (hoff : q =ᶠ[𝓝 z] 0 ∨ V (F z) < τ ∨
      ContDiffAt ℝ 1 q z ∧ ContDiffAt ℝ 2 F z ∧ ContDiffAt ℝ 2 V (F z) ∧ (Δ V) (F z) = 1) :
    let U (w : ℂ) := q w^2*phaseClip τ (V (F w))*fluxX F V w
    let W (w : ℂ) := q w^2*phaseClip τ (V (F w))*fluxY F V w
    ContDiffAt ℝ 1 U z ∧ ContDiffAt ℝ 1 W z ∧
      fderiv ℝ U z 1 + fderiv ℝ W z Complex.I = phaseFluxDensity F V q τ z := by
  intro U W
  have zeroCase (hu : U =ᶠ[𝓝 z] 0) (hw : W =ᶠ[𝓝 z] 0) (h : phaseFluxDensity F V q τ z = 0) :
      ContDiffAt ℝ 1 U z ∧ ContDiffAt ℝ 1 W z ∧
        fderiv ℝ U z 1 + fderiv ℝ W z Complex.I = phaseFluxDensity F V q τ z := by
    refine ⟨contDiffAt_const.congr_of_eventuallyEq hu,contDiffAt_const.congr_of_eventuallyEq hw,?_⟩
    rw [hu.fderiv_eq,hw.fderiv_eq,h]; simp
  rcases hoff with hq | hv | ⟨hq,hF,hV,he⟩
  · refine zeroCase ?_ ?_ ?_
    · filter_upwards [hq] with w hw; simp [U,hw]
    · filter_upwards [hq] with w hw; simp [W,hw]
    · simp [phaseFluxDensity,hq.self_of_nhds]
  · have H := hc.eventually_lt (continuousAt_const (y := τ)) hv
    have Hz (w : ℂ) (hw : (V ∘ F) w < τ) : phaseClip τ (V (F w)) = 0 := phaseClip_zero hτ hw.le
    refine zeroCase ?_ ?_ ?_
    · filter_upwards [H] with w hw; simp [U,Hz w hw]
    · filter_upwards [H] with w hw; simp [W,Hz w hw]
    · simp [phaseFluxDensity,phaseClip_zero hτ hv.le,smoothTransition.zero_of_nonpos
        (sub_nonpos.mpr ((div_le_one hτ).mpr hv.le))]
  have hf := hF.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  have hv := hV.of_le (show (1:ℕ∞ω) ≤ 2 by decide)
  have hn := (phaseClip_smooth τ).contDiffAt (x := V (F z)) |>.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)
  have hP := (hq.pow 2).mul (hn.comp z (hv.comp z hf))
  have hA (c e : ℂ) :
      ContDiffAt ℝ 1 (fun w : ℂ => fderiv ℝ V (F w) (c*fderiv ℝ F w e)) z :=
    ((hV.fderiv_right (m := 1) (by decide)).comp z hf).clm_apply
      (contDiffAt_const.mul ((hF.fderiv_right (m := 1) (by decide)).clm_apply contDiffAt_const))
  have hX : ContDiffAt ℝ 1 (fluxX F V) z := hA _ _
  have hY : ContDiffAt ℝ 1 (fluxY F V) z := hA _ _
  refine ⟨hP.mul hX,hP.mul hY,?_⟩
  let v := V ∘ F
  let b := phaseClip τ (v z)
  let d := smoothTransition (v z/τ-1)
  have hdv : DifferentiableAt ℝ v z := (hv.comp z hf).differentiableAt one_ne_zero
  have hdb := (phaseClip_deriv hτ (v z)).comp_hasFDerivAt z hdv.hasFDerivAt
  have hdq := hq.differentiableAt one_ne_zero
  have HD := ((hdq.hasFDerivAt.pow 2).mul hdb)
  have DX := congrArg (fun l : ℂ →L[ℝ] ℝ => l 1)
    ((HD.mul (hX.differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  have DY := congrArg (fun l : ℂ →L[ℝ] ℝ => l Complex.I)
    ((HD.mul (hY.differentiableAt one_ne_zero).hasFDerivAt).fderiv)
  change fderiv ℝ U z 1 + fderiv ℝ W z Complex.I = _
  change fderiv ℝ U z 1 = _ at DX
  change fderiv ℝ W z Complex.I = _ at DY
  rw [DX,DY]
  simp only [add_apply,smul_apply,smul_eq_mul, Nat.reduceSubDiff,pow_one,Pi.mul_apply,Function.comp_apply]
  have HE := cofactor_energy (F := F) (V := V) (z := z) (hf.differentiableAt one_ne_zero) (hv.differentiableAt one_ne_zero)
  have HP := piola_laplacian hF hV
  rw [he,mul_one] at HP
  change fderiv ℝ v z 1 * _ + fderiv ℝ v z Complex.I * _ = _ at HE
  dsimp only [phaseFluxDensity]
  change _ = q z^2*(smoothTransition (v z/τ-1)*chartJacobian F z*gradientPair V V (F z)+phaseClip τ (v z)*chartJacobian F z)+2*q z*phaseClip τ (v z)*_
  linear_combination q z^2*smoothTransition (v z/τ-1)*HE + q z^2*phaseClip τ (v z)*HP

theorem clipped_rectangle_green {F : ℂ → ℂ} {V q : ℂ → ℝ} {R t τ : ℝ}
    (hR : 0 ≤ R) (ht : t ≤ R) (hτ : 0 < τ) (hc : Continuous (V ∘ F))
    (hreg : ∀ z ∈ upperRect R t, q =ᶠ[𝓝 z] 0 ∨ V (F z) < τ ∨
      ContDiffAt ℝ 1 q z ∧ ContDiffAt ℝ 2 F z ∧ ContDiffAt ℝ 2 V (F z) ∧ (Δ V) (F z) = 1)
    (hside : ∀ s ∈ Icc t R, q ⟨R,s⟩ = 0 ∧ q ⟨-R,s⟩ = 0)
    (htop : ∀ s ∈ Icc (-R) R, q ⟨s,R⟩*phaseClip τ (V (F ⟨s,R⟩)) = 0) :
    (∫ z in upperRect R t, phaseFluxDensity F V q τ z) =
      -(∫ s in Icc (-R) R, q ⟨s,t⟩^2*phaseClip τ (V (F ⟨s,t⟩))*fluxY F V ⟨s,t⟩) := by
  let U (w : ℂ) := q w^2*phaseClip τ (V (F w))*fluxX F V w
  let W (w : ℂ) := q w^2*phaseClip τ (V (F w))*fluxY F V w
  have H z (hz : z ∈ upperRect R t) := clipped_fields hτ (hc.continuousAt (x := z)) (hreg z hz)
  have hm : MeasurableSet (upperRect R t) := by
    exact (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
      ((measurableSet_le Complex.continuous_re.measurable measurable_const).inter
      ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
      (measurableSet_le Complex.continuous_im.measurable measurable_const)))
  have HI := rectangular_bottom_flux (U := U) (W := W) hR ht (fun z hz => (H z hz).1)
    (fun z hz => (H z hz).2.1) ⟨fun s hs => by simp [U,(hside s hs).1,(hside s hs).2],
      fun s hs => by dsimp [W]; rw [pow_two,mul_assoc _ _ (phaseClip _ _),htop s hs]; ring⟩
  refine Eq.trans (setIntegral_congr_fun hm (fun z hz => (H z hz).2.2.symm)) HI

end Muskat.Proof
