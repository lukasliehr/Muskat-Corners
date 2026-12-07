module

public import Muskat.Two.AngularSpectrum

@[expose] public section

/-! # Winding for every nonzero vector in an angular eigenspace -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two

theorem ellipsePhase_add_int_pi (m x : ℝ) (j : ℤ) :
    ellipsePhase m (x+j*π)=ellipsePhase m x+j*π := by
  cases j with
  | ofNat n => exact ellipsePhase_add_nat_pi m x n
  | negSucc n =>
    have H := ellipsePhase_add_nat_pi m (x-((n:ℝ)+1)*π) (n+1)
    push_cast at H ⊢
    rw [show x-((n:ℝ)+1)*π+((n:ℝ)+1)*π=x by ring] at H
    rw [show x+(-(↑n+1))*π=x-((n:ℝ)+1)*π by ring];linarith

theorem winding_increment {γ : C(I,ℂ)} (hcl : γ 0=γ 1) (hne : ∀ t, γ t ≠ 0)
    {p : I → ℝ} (hp : Continuous p) (hphase : ∀ t, ‖γ t‖ • unitPhase (p t)=γ t) :
    p 1-p 0 = 2*π*(windingNumber γ 0:ℝ) := by
  let L : C(I,ℂ) := ⟨fun t => (Real.log ‖γ t‖ : ℂ)+(p t : ℂ)*Complex.I,
    (Complex.continuous_ofReal.comp (γ.continuous.norm.log (fun t => norm_ne_zero_iff.mpr (hne t)))).add
      ((Complex.continuous_ofReal.comp hp).mul continuous_const)⟩
  have H := windingNumber_spec hcl hne (L:=L) (fun t => by
    change Complex.exp ((Real.log ‖γ t‖ : ℂ)+(p t:ℂ)*Complex.I)=γ t-0
    rw [Complex.exp_add,← Complex.ofReal_exp,Real.exp_log (norm_pos_iff.mpr (hne t)),sub_zero]
    exact hphase t)
  simpa [L,Complex.mul_im] using congrArg Complex.im H

namespace AngularCone.Transfer
open AngularRadial
variable {C : AngularCone} {k : ℝ}

theorem left_polar (Q : C.Transfer k) (θ : ℝ) :
    arc C.lower k Q.left θ = ‖Q.left‖ • ellipsePoint C.lower (Q.left.arg+k*θ) := by
  rw [← stretch_unitPhase,unitPhase_add,← stretch_real_smul,← smul_mul_assoc]
  rw [Complex.real_smul,unitPhase,Complex.norm_mul_exp_arg_mul_I]
  rfl

/-- At the interface, changing the unit of the conjugate is a positive stretch
by the viscosity ratio. -/
theorem right_polar (Q : C.Transfer k) (θ : ℝ) :
    arc C.upper k Q.right θ =
      (‖Q.left‖*‖ellipsePoint (C.lower/C.upper) (Q.left.arg+k*C.lowerAngle)‖) •
        ellipsePoint C.upper (ellipsePhase (C.lower/C.upper) (Q.left.arg+k*C.lowerAngle)+k*(θ-C.lowerAngle)) := by
  let x := Q.left.arg+k*C.lowerAngle
  let m := C.lower/C.upper
  have H := congrArg (stretch C.upper⁻¹) Q.seam.symm
  rw [Q.left_polar,stretch_real_smul,stretch_ellipse] at H
  change stretch C.upper⁻¹ (stretch C.upper (Q.right*unitPhase (k*C.lowerAngle))) = _ at H
  rw [stretch_comp,inv_mul_cancel₀ C.upper_pos.ne',stretch_one,show C.upper⁻¹*C.lower = m by dsimp [m];ring] at H
  change Q.right*unitPhase (k*C.lowerAngle)=‖Q.left‖ • ellipsePoint m x at H
  have U : Q.right*unitPhase (k*θ)= (‖Q.left‖*‖ellipsePoint m x‖) •
      unitPhase (ellipsePhase m x+k*(θ-C.lowerAngle)) := by
    rw [unitPhase_add,mul_smul,← smul_mul_assoc,ellipsePhase_polar (div_pos C.lower_pos C.upper_pos),
      ← smul_mul_assoc,← H,mul_assoc,← unitPhase_add,show k*C.lowerAngle+k*(θ-C.lowerAngle)=k*θ by ring]
  exact (congrArg (stretch C.upper) U).trans (by rw [stretch_real_smul,stretch_unitPhase])

def phase (Q : C.Transfer k) (θ : ℝ) : ℝ :=
  if θ ≤ C.lowerAngle then ellipsePhase C.lower (Q.left.arg+k*θ)
  else ellipsePhase C.upper (ellipsePhase (C.lower/C.upper) (Q.left.arg+k*C.lowerAngle)+k*(θ-C.lowerAngle))

theorem phase_continuous (Q : C.Transfer k) : Continuous Q.phase := by
  apply Continuous.if_le
  · exact (ellipsePhase_continuous C.lower_pos).comp (continuous_const.add (continuous_const.mul continuous_id))
  · exact (ellipsePhase_continuous C.upper_pos).comp (continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const)))
  · exact continuous_id
  · exact continuous_const
  · intro θ hθ;subst θ
    rw [sub_self,mul_zero,add_zero,ellipsePhase_comp C.upper_pos (div_pos C.lower_pos C.upper_pos),
      show C.upper*(C.lower/C.upper)=C.lower by field_simp [C.upper_pos.ne']]

theorem normalized_phase (Q : C.Transfer k) (θ : ℝ) :
    ‖Q.value θ‖ • unitPhase (Q.phase θ) = Q.value θ := by
  rw [value,phase]
  split_ifs with h
  · rw [Q.left_polar,norm_smul,Real.norm_eq_abs,abs_norm,mul_smul,ellipsePhase_polar C.lower_pos]
  · rw [Q.right_polar,norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
      mul_smul,ellipsePhase_polar C.upper_pos]

def loop (Q : C.Transfer k) : C(I,ℂ) :=
  ⟨fun t => Q.value (C.theta t),Q.value_continuous.comp (C.theta_continuous.comp continuous_subtype_val)⟩

theorem loop_closed (Q : C.Transfer k) : Q.loop 0=Q.loop 1 := by
  change Q.value (C.theta 0) = Q.value (C.theta 1)
  rw [C.theta_zero,C.theta_one,Q.value_periodic]

/-- Every periodic angular transfer vector has winding within a half of its
degree. This includes arbitrary vectors at repeated degrees. -/
theorem winding_error {Q : C.Transfer k} (hQ : Q ≠ 0) :
    |(windingNumber Q.loop 0:ℝ)-k| < 1/2 := by
  let j := windingNumber Q.loop 0
  let x := Q.left.arg+k*(-C.lowerAngle)
  let y := Q.left.arg+k*C.lowerAngle
  let z := ellipsePhase (C.lower/C.upper) y+k*(2*π-C.lowerAngle-C.lowerAngle)
  have H := winding_increment Q.loop_closed (fun t => Q.value_ne hQ _)
    (Q.phase_continuous.comp (C.theta_continuous.comp continuous_subtype_val)) (fun t => Q.normalized_phase _)
  change Q.phase (C.theta 1)-Q.phase (C.theta 0) = 2*π*(j:ℝ) at H
  rw [C.theta_one,C.theta_zero,phase,if_neg (by linarith [C.angle_lt,Real.pi_pos] : ¬2*π-C.lowerAngle ≤ C.lowerAngle),
    phase,if_pos (by linarith [C.angle_pos] : -C.lowerAngle ≤ C.lowerAngle)] at H
  change ellipsePhase C.upper z-ellipsePhase C.lower x=2*π*(j:ℝ) at H
  have hLift : ellipsePhase (C.upper/C.lower) z = x +((2*j:ℤ):ℝ)*π := by
    apply (ellipsePhase_strictMono C.lower_pos).injective
    rw [ellipsePhase_comp C.lower_pos (div_pos C.upper_pos C.lower_pos),
      show C.lower*(C.upper/C.lower)=C.upper by field_simp [C.lower_pos.ne'],ellipsePhase_add_int_pi]
    push_cast;linarith
  have h₁ := abs_lt.mp (ellipsePhase_error (C.lower/C.upper) y)
  have h₂ := abs_lt.mp (ellipsePhase_error (C.upper/C.lower) z)
  rw [hLift] at h₂
  dsimp [x,y,z] at h₁ h₂
  push_cast at h₂
  change |(j:ℝ)-k| < 1/2
  rw [abs_lt]
  constructor <;> apply (mul_lt_mul_iff_left₀ Real.pi_pos).mp <;> linarith

end AngularCone.Transfer
end Muskat.Two
