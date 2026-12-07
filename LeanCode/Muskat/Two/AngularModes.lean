module

public import Muskat.Two.AngularTransfer

@[expose] public section

/-! # Periodic angular stream and conjugate modes, with their actual winding -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two

theorem ellipsePoint_continuous (m : ℝ) : Continuous (ellipsePoint m) :=
  Complex.equivRealProdCLM.symm.continuous.comp (Real.continuous_cos.prodMk (continuous_const.mul Real.continuous_sin))

theorem unitPhase_continuous : Continuous unitPhase := by unfold unitPhase;fun_prop

theorem unitPhase_add (x y : ℝ) : unitPhase (x+y) = unitPhase x*unitPhase y := by
  simp [unitPhase,add_mul,Complex.exp_add]

/-- A nonzero curve with a lifted angle and positive radius has winding equal
to the increment of that angle in units of a full turn. -/
theorem windingNumber_of_polar {a r : I → ℝ} (ha : Continuous a) (hr : Continuous r)
    (hp : ∀ t, 0 < r t) (hcl : r 1=r 0) {j : ℤ} (hj : a 1-a 0=2*π*(j:ℝ))
    {γ : C(I,ℂ)} (hγ : ∀ t, γ t = r t • unitPhase (a t)) :
    windingNumber γ 0 = j := by
  let L : C(I,ℂ) := ⟨fun t => (Real.log (r t) : ℂ)+(a t : ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp (hr.log (fun t => (hp t).ne'))).add ((Complex.continuous_ofReal.comp ha).mul continuous_const)⟩
  have he (t : I) : Complex.exp (L t) = γ t := by
    change Complex.exp ((Real.log (r t) : ℂ)+(a t : ℂ)*Complex.I) = _
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (hp t),hγ,Complex.real_smul];rfl
  have inc : L 1 - L 0 = 2*π*Complex.I*j := by
    apply Complex.ext <;> simp [L,hcl,Complex.mul_re,Complex.mul_im] <;> linarith
  have close : γ 0=γ 1 := by
    rw [← he 0,← he 1,Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-j,?_⟩
    push_cast;linear_combination -inc
  have H := windingNumber_spec close (fun t => he t ▸ Complex.exp_ne_zero _) (L := L)
    (fun t => by simpa [shiftedCurve] using he t)
  rw [inc] at H
  have hh := congrArg Complex.im H
  simp [Complex.mul_im] at hh
  exact hh.symm

namespace AngularCone
variable (C : AngularCone)

/-- The amplitude on the positive half-circle. It agrees on the two sides
of the interface because of the change of elliptic polar coordinates. -/
def positiveRadius (odd : Bool) (k θ : ℝ) : ℝ :=
  if θ ≤ C.lowerAngle then ‖ellipsePoint C.lower (parityAxis odd+k*θ)‖
  else ‖ellipsePoint (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)‖ *
    ‖ellipsePoint C.upper (ellipsePhase (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)+k*(θ-C.lowerAngle))‖

theorem positiveRadius_continuous (odd : Bool) (k : ℝ) : Continuous (C.positiveRadius odd k) := by
  unfold positiveRadius
  apply Continuous.if_le
  · exact ((ellipsePoint_continuous C.lower).comp (continuous_const.add (continuous_const.mul continuous_id))).norm
  · exact continuous_const.mul (((ellipsePoint_continuous C.upper).comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))).norm)
  · exact continuous_id
  · exact continuous_const
  · intro θ hθ; subst θ; rw [sub_self,mul_zero,add_zero]
    have H := congrArg (stretch C.upper) (ellipsePhase_polar (div_pos C.lower_pos C.upper_pos) (parityAxis odd+k*C.lowerAngle))
    rw [stretch_real_smul,stretch_unitPhase,stretch_ellipse,show C.upper*(C.lower/C.upper) = C.lower by field_simp [C.upper_pos.ne']] at H
    simpa [norm_smul] using (congrArg norm H).symm

theorem positiveRadius_pos (odd : Bool) (k θ : ℝ) : 0 < C.positiveRadius odd k θ := by
  rw [positiveRadius];split
  · exact norm_pos_iff.mpr (ellipsePoint_ne C.lower_pos _)
  · exact mul_pos (norm_pos_iff.mpr (ellipsePoint_ne (div_pos C.lower_pos C.upper_pos) _))
      (norm_pos_iff.mpr (ellipsePoint_ne C.upper_pos _))

/-- The angular stream and conjugate in physical coordinates. -/
def mode (odd : Bool) (j : ℕ+) (θ : ℝ) : ℂ :=
  C.positiveRadius odd (C.degree odd j) |θ| • unitPhase (C.argument odd (C.degree odd j) θ)

theorem mode_continuous (odd : Bool) (j : ℕ+) : Continuous (C.mode odd j) :=
  ((C.positiveRadius_continuous odd _).comp continuous_abs).smul (unitPhase_continuous.comp (C.argument_continuous odd _))

theorem mode_ne (odd : Bool) (j : ℕ+) (θ : ℝ) : C.mode odd j θ ≠ 0 :=
  smul_ne_zero (C.positiveRadius_pos _ _ _).ne' (Complex.exp_ne_zero _)

/-- Arc parameterization, from minus pi to pi. -/
def polarAngle (t : I) : ℝ := -π+2*π*(t:ℝ)

theorem polarAngle_continuous : Continuous polarAngle := by unfold polarAngle;fun_prop
@[simp] theorem polarAngle_zero : polarAngle 0 = -π := by simp [polarAngle]
@[simp] theorem polarAngle_one : polarAngle 1 = π := by simp [polarAngle];ring

def modeLoop (odd : Bool) (j : ℕ+) : C(I,ℂ) :=
  ⟨fun t => C.mode odd j (polarAngle t),(C.mode_continuous odd j).comp polarAngle_continuous⟩

theorem mode_winding (odd : Bool) (j : ℕ+) : windingNumber (C.modeLoop odd j) 0 = (j:ℕ) := by
  apply windingNumber_of_polar
    ((C.argument_continuous odd (C.degree odd j)).comp polarAngle_continuous)
    ((C.positiveRadius_continuous odd (C.degree odd j)).comp (continuous_abs.comp polarAngle_continuous))
    (fun t => C.positiveRadius_pos _ _ _)
  · simp
  · simp [C.argument_increment]
  · intro t;rfl

theorem mode_lower_positive (odd : Bool) (j : ℕ+) {θ : ℝ} (hθ : 0 ≤ θ) (hα : θ ≤ C.lowerAngle) :
    C.mode odd j θ = ellipsePoint C.lower (parityAxis odd + C.degree odd j*θ) := by
  simp only [mode,abs_of_nonneg hθ,positiveRadius,if_pos hα,argument,if_pos hθ,positiveArgument]
  exact ellipsePhase_polar C.lower_pos _

theorem first_mode_stream_ray_ne (odd : Bool) : (C.mode odd 1 C.lowerAngle).re ≠ 0 := by
  rw [C.mode_lower_positive odd 1 C.angle_pos.le le_rfl]
  exact C.first_stream_ray_ne odd

end AngularCone
end Muskat.Two
