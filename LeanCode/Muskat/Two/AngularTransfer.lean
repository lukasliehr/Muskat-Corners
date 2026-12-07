module

public import Muskat.Two.AngularDegrees
public import Muskat.Analysis.Winding

@[expose] public section

/-! # Angular transfer and lifted arguments of the cone modes -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex unitInterval
open scoped Topology

namespace Muskat.Two

/-- A positive vertical stretching in the angular transfer matrix. -/
def stretch (m : ℝ) (z : ℂ) : ℂ := ⟨z.re,m*z.im⟩

theorem stretch_continuous (m : ℝ) : Continuous (stretch m) :=
  Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk (continuous_const.mul Complex.continuous_im))

theorem stretch_ellipse (m n x : ℝ) : stretch m (ellipsePoint n x) = ellipsePoint (m*n) x := by
  apply Complex.ext <;> simp [stretch,ellipsePoint,mul_assoc]

theorem stretch_real_smul (m r : ℝ) (z : ℂ) : stretch m (r • z) = r • stretch m z := by
  apply Complex.ext <;> simp [stretch] <;> ring

def unitPhase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)

@[simp] theorem unitPhase_norm (x : ℝ) : ‖unitPhase x‖ = 1 := by simp [unitPhase]

theorem stretch_unitPhase (m x : ℝ) : stretch m (unitPhase x) = ellipsePoint m x := by
  apply Complex.ext <;> simp [stretch,unitPhase,ellipsePoint,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]

theorem ellipsePoint_ne {m : ℝ} (hm : 0 < m) (x : ℝ) : ellipsePoint m x ≠ 0 := by
  intro h
  have H := ellipsePhase_normalizes hm x
  rw [h,zero_div] at H
  exact Complex.exp_ne_zero _ H

theorem ellipsePhase_polar {m : ℝ} (hm : 0 < m) (x : ℝ) :
    ‖ellipsePoint m x‖ • unitPhase (ellipsePhase m x) = ellipsePoint m x := by
  rw [unitPhase,ellipsePhase_normalizes hm,Complex.real_smul,mul_comm,div_mul_cancel₀]
  exact_mod_cast norm_ne_zero_iff.mpr (ellipsePoint_ne hm x)

theorem ellipsePhase_comp {m n : ℝ} (hm : 0 < m) (hn : 0 < n) (x : ℝ) :
    ellipsePhase m (ellipsePhase n x) = ellipsePhase (m*n) x := by
  let t := ellipsePhase n x
  have hv := congrArg (stretch m) (ellipsePhase_polar hn x)
  rw [stretch_real_smul,stretch_unitPhase,stretch_ellipse] at hv
  change ‖ellipsePoint n x‖ • ellipsePoint m t = _ at hv
  have hr := congrArg norm hv
  simp only [norm_smul,Real.norm_eq_abs,abs_norm] at hr
  have he : unitPhase (ellipsePhase m t) = unitPhase (ellipsePhase (m*n) x) := by
    have A := ellipsePhase_polar hm t
    have B := ellipsePhase_polar (mul_pos hm hn) x
    rw [← hr,mul_smul,← hv] at B
    have h₁ := (smul_right_injective ℂ (norm_ne_zero_iff.mpr (ellipsePoint_ne hn x))) B
    exact ((smul_right_injective ℂ (norm_ne_zero_iff.mpr (ellipsePoint_ne hm t))) (h₁.trans A.symm)).symm
  obtain ⟨j,hj⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have h := congrArg Complex.im hj
  simp [Complex.mul_im] at h
  have bound : |ellipsePhase m t-ellipsePhase (m*n) x| < 2*π := by
    have h₁ := abs_lt.mp (ellipsePhase_error m t)
    have h₂ := abs_lt.mp (ellipsePhase_error n x)
    have h₃ := abs_lt.mp (ellipsePhase_error (m*n) x)
    dsimp [t] at *; rw [abs_lt]; constructor <;> linarith [Real.pi_pos]
  have hj0 : j = 0 := by
    by_contra hnz
    have ha : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hnz
    rw [show ellipsePhase m t-ellipsePhase (m*n) x = (j:ℝ)*(2*π) by linarith,abs_mul,abs_of_pos Real.two_pi_pos] at bound
    nlinarith only [bound,mul_le_mul_of_nonneg_right ha Real.two_pi_pos.le]
  simpa [hj0] using h

@[simp] theorem ellipsePhase_axis (m : ℝ) (odd : Bool) :
    ellipsePhase m (AngularCone.parityAxis odd) = AngularCone.parityAxis odd := by
  cases odd <;> simp [AngularCone.parityAxis]

theorem ellipsePhase_add_nat_pi (m x : ℝ) (j : ℕ) :
    ellipsePhase m (x+j*π) = ellipsePhase m x+j*π := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,ellipsePhase_add_pi,ih];ring

namespace AngularCone

variable (C : AngularCone)

/-- Lifted physical angle on the half-circle from its symmetry axis. -/
def positiveArgument (odd : Bool) (k θ : ℝ) : ℝ :=
  if θ ≤ C.lowerAngle then ellipsePhase C.lower (parityAxis odd+k*θ)
  else ellipsePhase C.upper (ellipsePhase (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)+k*(θ-C.lowerAngle))

theorem positiveArgument_continuous (odd : Bool) (k : ℝ) : Continuous (C.positiveArgument odd k) := by
  unfold positiveArgument
  apply Continuous.if_le
  · exact (ellipsePhase_continuous C.lower_pos).comp (continuous_const.add (continuous_const.mul continuous_id))
  · exact (ellipsePhase_continuous C.upper_pos).comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  · exact continuous_id
  · exact continuous_const
  · intro x hx
    change x = C.lowerAngle at hx
    rw [hx,sub_self,mul_zero,add_zero,ellipsePhase_comp C.upper_pos (div_pos C.lower_pos C.upper_pos)]
    field_simp [C.upper_pos.ne']

@[simp] theorem positiveArgument_zero (odd : Bool) (k : ℝ) :
    C.positiveArgument odd k 0 = parityAxis odd := by simp [positiveArgument,C.angle_pos.le]

theorem positiveArgument_pi (odd : Bool) (j : ℕ+) :
    C.positiveArgument odd (C.degree odd j) π = parityAxis odd+(j:ℝ)*π := by
  have H := C.degree_spec odd j
  dsimp [halfPhase] at H
  rw [positiveArgument,if_neg (by linarith [C.angle_lt,Real.pi_pos] : ¬π ≤ C.lowerAngle)]
  rw [show ellipsePhase _ _ + _ = parityAxis odd+(j:ℝ)*π by linarith]
  exact (ellipsePhase_add_nat_pi C.upper _ j).trans (by rw [ellipsePhase_axis])

/-- Reflection about the initial axis extends the phase through both half-circles. -/
def argument (odd : Bool) (k θ : ℝ) : ℝ :=
  if 0 ≤ θ then C.positiveArgument odd k θ else 2*parityAxis odd-C.positiveArgument odd k (-θ)

theorem argument_continuous (odd : Bool) (k : ℝ) : Continuous (C.argument odd k) := by
  unfold argument
  apply Continuous.if_le
  · exact C.positiveArgument_continuous odd k
  · exact continuous_const.sub ((C.positiveArgument_continuous odd k).comp continuous_neg)
  · exact continuous_const
  · exact continuous_id
  · intro x hx; change 0=x at hx; subst x; simp; ring

theorem argument_increment (odd : Bool) (j : ℕ+) :
    C.argument odd (C.degree odd j) π - C.argument odd (C.degree odd j) (-π) = 2*π*(j:ℝ) := by
  simp [argument,Real.pi_pos.le,Real.pi_pos.not_ge,C.positiveArgument_pi];ring

end AngularCone
end Muskat.Two
