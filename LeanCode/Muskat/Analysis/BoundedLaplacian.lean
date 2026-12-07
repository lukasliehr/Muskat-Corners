module

public import Muskat.One.Gradient

@[expose] public section

/-! # Interior estimates for a bounded distributional source -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric ContinuousLinearMap
open scoped ContDiff Laplacian Topology Convolution
namespace Muskat.Proof

/-- Smoothing a weak solution also smooths its source in every ball
containing the support of the translated test. -/
theorem mollifier_laplacian {U : Set ℂ} {u h : ℂ → ℝ} (hu : LocallyIntegrable u)
    (he : WeakLap U u h) (b : ContDiffBump (0 : ℂ)) {x : ℂ} (hx : closedBall x b.rOut ⊆ U) :
    (Δ (u ⋆[lsmul ℝ ℝ] b.normed volume)) x = (h ⋆[lsmul ℝ ℝ] b.normed volume) x := by
  let φ (y : ℂ) := b.normed volume (x-y)
  have hc : ContDiff ℝ ∞ φ := b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hball : tsupport φ ⊆ closedBall x b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    change x-z ∈ Function.support (b.normed volume) at hz
    rw [b.support_normed_eq, mem_ball, dist_zero_right] at hz
    simpa [mem_closedBall, dist_eq_norm_sub, norm_sub_rev] using hz.le
  have ht : IsTestOn U φ :=
    ⟨hc, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hball, hball.trans hx⟩
  have H := he φ ht
  rw [setIntegral_mul_test ((tsupport_laplacian_subset φ).trans ht.2.2),setIntegral_mul_test ht.2.2] at H
  rw [laplacian_convolution_right hu (b.contDiff_normed (n := 2)) b.hasCompactSupport_normed]
  change (∫ y, u y * (Δ (b.normed volume)) (x-y)) = ∫ y, h y * φ y
  simpa only [φ,laplacian_const_sub_comp (b.contDiff_normed (n := 2))] using H

theorem mollifier_bounds {u : ℂ → ℝ} {M : ℝ} (hu : LocallyIntegrable u)
    (hb : ∀ᵐ z ∂volume, u z ∈ Icc 0 M) (b : ContDiffBump (0 : ℂ)) (x : ℂ) :
    (u ⋆[lsmul ℝ ℝ] b.normed volume) x ∈ Icc 0 M := by
  let φ (y : ℂ) := b.normed volume (x-y)
  have hc := (b.hasCompactSupport_normed (μ := (volume : Measure ℂ))).convolutionExists_right (lsmul ℝ ℝ) hu ((b.contDiff_normed (n := 2) (μ := (volume : Measure ℂ))).continuous) x
  have hi : Integrable φ := (volume.measurePreserving_sub_left x).integrable_comp_of_integrable b.integrable_normed
  have mass : (∫ y, φ y) = 1 := ((volume.measurePreserving_sub_left x).integral_comp
    (Homeomorph.subLeft x).measurableEmbedding _).trans b.integral_normed
  change (∫ y, u y * φ y) ∈ Icc 0 M
  constructor
  · apply integral_nonneg_of_ae
    filter_upwards [hb] with y hy using mul_nonneg hy.1 (b.nonneg_normed _)
  · calc
      _ ≤ ∫ y, M * φ y := integral_mono_ae hc (hi.const_mul M)
        (hb.mono fun y hy => mul_le_mul_of_nonneg_right hy.2 (b.nonneg_normed _))
      _ = M := by rw [integral_const_mul,mass,mul_one]

theorem classical_replacement_bounds {u : ℂ → ℝ} (cu : ContDiff ℝ 2 u) (c : ℂ)
    {r : ℝ} (hr : 0 < r) (hb : ∀ z ∈ ball c r, (Δ u) z ∈ Icc 0 1) :
    ∀ w ∈ ball c r, u w ≤ poissonExtension c r u w ∧ poissonExtension c r u w ≤ u w+r^2 := by
  let U := ball c r
  let q (z : ℂ) := (c.re-z.re)^2
  have cq : ContDiff ℝ 2 q := (contDiff_const.sub Complex.reCLM.contDiff).pow 2
  have hu := weakLap_of_contDiffAt (U := U) measurableSet_ball (u := u) fun _ _ => cu.contDiffAt
  have hq := weakLap_of_contDiffAt (U := U) measurableSet_ball (u := q) fun _ _ => cq.contDiffAt
  have hqe : Δ q = fun _ => 2 := by
    funext y
    exact (laplacian_const_sub_comp (k := fun z : ℂ => z.re^2) (Complex.reCLM.contDiff.pow 2) c y).trans
      (laplacian_re_sq _)
  rw [hqe] at hq
  have hlap : Continuous (Δ u) := by
    have H (e : ℂ) : Continuous (spatialD e (spatialD e u)) :=
      (((((cu.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).fderiv_right
        (m := 0) (by decide)).clm_apply contDiff_const).continuous)
    exact (H 1 |>.add (H Complex.I)).congr (fun z => (laplacian_eq_spatialD cu.contDiffAt).symm)
  apply replacement_bounds_local cu.continuous c hr (U := U) Subset.rfl (hu.subharmonic ?_)
    ((hq.sub hu cq.continuous.locallyIntegrable cu.continuous.locallyIntegrable
      continuous_const.locallyIntegrable hlap.locallyIntegrable).subharmonic ?_)
  · filter_upwards [self_mem_ae_restrict (measurableSet_ball (x := c) (ε := r))] with z hz using (hb z hz).1
  · filter_upwards [self_mem_ae_restrict (measurableSet_ball (x := c) (ε := r))] with z hz
    change 0 ≤ 2-(Δ u) z
    linarith [(hb z hz).2]

theorem classical_poisson_gradient_error {u : ℂ → ℝ} (cu : ContDiff ℝ 2 u) (c : ℂ)
    {r : ℝ} (hr : 0 < r) (hb : ∀ z ∈ ball c r, (Δ u) z ∈ Icc 0 1) :
    ‖fderiv ℝ u c - fderiv ℝ (poissonExtension c r u) c‖ ≤ 48*r := by
  apply poisson_gradient_error_local (cu.of_le (by decide)) c hr
  intro t ht htr w hw
  exact classical_replacement_bounds cu c ht (fun z hz => hb z (ball_subset_ball htr hz)) w hw

end Muskat.Proof
