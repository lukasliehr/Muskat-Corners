module

public import Muskat.Analysis.WeakGradient
public import Muskat.Analysis.Scale

@[expose] public section

/-! # A compact radial Weiss weight and the homogeneity defect -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- The factor left by differentiating the squared positive-part disk weight. -/
def diskFactor (z : ℂ) : ℝ := max 0 (1 - ‖z‖^2)

/-- The C¹ weight is positive in the open unit disk and zero on its exterior. -/
def diskWeight (z : ℂ) : ℝ := (diskFactor z)^2

theorem diskFactor_continuous : Continuous diskFactor := continuous_const.max (continuous_const.sub (continuous_norm.pow 2))

theorem diskFactor_nonneg (z : ℂ) : 0 ≤ diskFactor z := le_max_left _ _

theorem diskFactor_le_one (z : ℂ) : diskFactor z ≤ 1 := max_le zero_le_one (by linarith [sq_nonneg ‖z‖])

theorem diskFactor_pos {z : ℂ} (hz : z ∈ ball 0 1) : 0 < diskFactor z := by
  have h := mem_ball_zero_iff.mp hz
  exact lt_of_lt_of_le (by nlinarith [sq_lt_sq₀ (norm_nonneg z) zero_le_one |>.mpr h] : 0 < 1-‖z‖^2) (le_max_right _ _)

theorem diskFactor_zero {z : ℂ} (hz : 1 ≤ ‖z‖) : diskFactor z = 0 := max_eq_left (by nlinarith [sq_le_sq₀ zero_le_one (norm_nonneg z) |>.mpr hz])

theorem diskWeight_support : tsupport diskWeight ⊆ closedBall 0 1 := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  by_contra hn
  exact hz (by simp [diskWeight,diskFactor_zero (le_of_not_ge (show ¬‖z‖ ≤ 1 from fun H => hn (mem_closedBall_zero_iff.mpr H)))])

theorem sqPositive_deriv (s : ℝ) : HasDerivAt (fun x : ℝ => (max 0 x)^2) (2*max 0 s) s := by
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [max_eq_left h.le,mul_zero]
    apply (hasDerivAt_const s (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    simp [max_eq_left (le_of_lt (show y < 0 from hy))]
  · apply HasDerivAt.of_isLittleO
    apply Asymptotics.IsLittleO.of_bound
    intro ε hε
    filter_upwards [ball_mem_nhds (0:ℝ) hε] with y hy
    simp only [le_rfl,max_eq_left,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,smul_zero]
    have he := (mem_ball_zero_iff.mp hy).le
    by_cases h : y ≤ 0
    · simp [max_eq_left h,Real.norm_eq_abs]; positivity
    · have hpos := lt_of_not_ge h
      simp [max_eq_right hpos.le,Real.norm_eq_abs,abs_of_pos hpos] at he ⊢
      nlinarith [mul_le_mul_of_nonneg_right he hpos.le]
  · rw [max_eq_right h.le]
    apply (by simpa using hasDerivAt_pow 2 s : HasDerivAt (fun x : ℝ => x^2) (2*s) s).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy using congrArg (·^2) (max_eq_right (le_of_lt (show 0<y from hy)))

theorem sqPositive_smooth : ContDiff ℝ 1 (fun s : ℝ => (max 0 s)^2) := by
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun s => (sqPositive_deriv s).differentiableAt,?_⟩
  rw [show deriv (fun s : ℝ => (max 0 s)^2) = fun s => 2*max 0 s from funext (fun z => (sqPositive_deriv z).deriv)]
  fun_prop

theorem diskWeight_smooth : ContDiff ℝ 1 diskWeight :=
  sqPositive_smooth.comp (contDiff_const.sub (contDiff_norm_sq ℝ))

theorem diskWeight_spatialD (z v : ℂ) : spatialD v diskWeight z =
    -4*diskFactor z*(z.re*v.re + z.im*v.im) := by
  have hd := ((sqPositive_deriv (1-‖z‖^2)).comp_hasFDerivAt (f := fun z : ℂ => 1-‖z‖^2) z ((hasStrictFDerivAt_norm_sq z).hasFDerivAt.const_sub 1)).fderiv
  change fderiv ℝ diskWeight z = _ at hd
  rw [spatialD, hd]
  simp [diskFactor,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  ring

/-- Euler's degree-two defect, zero exactly for homogeneous solutions along each ray. -/
def radialDefect (u : ℂ → ℝ) (z : ℂ) := fderiv ℝ u z z - 2*u z

theorem radialDefect_continuous {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) : Continuous (radialDefect u) :=
  ((cu.continuous_fderiv (by decide)).clm_apply continuous_id).sub (continuous_const.mul cu.continuous)

theorem spatialD_rescaleField {u : ℂ → ℝ} (cu : Differentiable ℝ u) (c : ℂ) {r : ℝ} (hr : 0 < r) (z v : ℂ) :
    spatialD v (rescaleField u c r) z = spatialD v u (scalePoint c r z)/r := by
  have H := (((cu (scalePoint c r z)).hasFDerivAt.comp (f := scalePoint c r) z
    (((hasFDerivAt_id z).const_smul r).const_add c)).const_mul ((r^2)⁻¹)).fderiv
  have he : rescaleField u c r = fun w => (r^2)⁻¹ * u (scalePoint c r w) := by funext w; simp [rescaleField,div_eq_mul_inv,mul_comm]
  rw [he]
  change fderiv ℝ (fun w => (r^2)⁻¹ * u (scalePoint c r w)) z = _ at H
  rw [spatialD,H]
  simp [spatialD,div_eq_mul_inv]
  field_simp

/-- Variation with respect to the scale is the Euler defect divided by the scale. -/
theorem scale_derivative {u : ℂ → ℝ} (cu : Differentiable ℝ u) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    HasDerivAt (fun s : ℝ => rescaleField u 0 s z) (radialDefect (rescaleField u 0 r) z / r) r := by
  have h := ((cu (r•z)).hasFDerivAt.comp_hasDerivAt r (by simpa using (hasDerivAt_id r).smul_const z : HasDerivAt (fun q : ℝ => q • z) z r)).fun_div
    (hasDerivAt_pow 2 r) (pow_ne_zero _ hr.ne')
  change HasDerivAt (fun s : ℝ => u (0+s•z)/s^2) _ r
  simp only [zero_add]
  apply h.congr_deriv
  change _ = (spatialD z (rescaleField u 0 r) z - 2*rescaleField u 0 r z)/r
  rw [spatialD_rescaleField cu 0 hr]
  simp [rescaleField,scalePoint,spatialD]
  field_simp

end Muskat.Proof
