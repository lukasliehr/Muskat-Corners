module

public import Muskat.Two.AngularTwoModes

@[expose] public section

/-! # Physical two-mode coordinates of a two-phase cone -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two.AngularCone
open AngularRadial

variable (C : AngularCone)

/-- Open physical sector described on one angular branch. -/
def sector (a b : ℝ) : Set ℂ := Complex.exp '' {z : ℂ | z.im ∈ Ioo a b}

/-- A physical circle with initial point on the left interface. -/
def circleLoop (F : ℂ → ℂ) (hf : Continuous F) (r : ℝ) : C(I,ℂ) :=
  ⟨fun x => F (r • unitPhase (C.theta x)),hf.comp ((unitPhase_continuous.comp (C.theta_continuous.comp continuous_subtype_val)).const_smul r)⟩

theorem exp_logPoint (t θ : ℝ) : Complex.exp (logPoint t θ)=Real.exp t • unitPhase θ := by
  rw [logPoint,Complex.exp_add,Complex.real_smul,Complex.ofReal_exp];rfl

theorem unitPhase_period : Function.Periodic unitPhase (2*π) := by
  intro x;rw [unitPhase_add,show unitPhase (2*π)=1 by simp [unitPhase,Complex.exp_two_pi_mul_I],mul_one]

/-- Pull a continuous polynomial-growth conjugate pair to log-polar coordinates.
The physical analytic hypotheses use the stream plus i times the
viscosity-normalized conjugate in each open sector. -/
def ofPhysical {F : ℂ → ℂ} (hf : Continuous F) (h₀ : F 0=0)
    (hl : AnalyticOnNhd ℂ (fun z => stretch C.lower⁻¹ (F z)) (sector (-C.lowerAngle) C.lowerAngle))
    (hu : AnalyticOnNhd ℂ (fun z => stretch C.upper⁻¹ (F z)) (sector C.lowerAngle (2*π-C.lowerAngle)))
    {P G : ℝ} (hP : 0 ≤ P) (hG : ∀ z, ‖F z‖ ≤ G*(1+‖z‖^P)) : C.LogSolution where
  value z := F (Complex.exp z)
  continuous := hf.comp Complex.continuous_exp
  differentiable_left z hz := ((hl _ ⟨z,hz,rfl⟩).differentiableAt.comp z Complex.differentiableAt_exp).differentiableWithinAt
  differentiable_right z hz := ((hu _ ⟨z,hz,rfl⟩).differentiableAt.comp z Complex.differentiableAt_exp).differentiableWithinAt
  periodic t := by
    simp only [exp_logPoint]
    rw [show 2*π-C.lowerAngle=(-C.lowerAngle)+2*π by ring,unitPhase_period]
  at_vertex θ := by
    simp only [exp_logPoint]
    have H := Real.tendsto_exp_atBot.smul_const (unitPhase θ)
    simpa [h₀,Function.comp_def] using hf.continuousAt.tendsto.comp H
  power := P
  power_nonnegative := hP
  growth := ⟨G,fun t θ => by
    simpa [exp_logPoint,norm_smul,unitPhase_norm,abs_of_pos (Real.exp_pos _),← Real.exp_mul,mul_comm t P] using hG (Complex.exp (logPoint t θ))⟩

/-- Two-mode cone classification in physical polar coordinates. The two
canonical stream values at the right interface are nonzero by `canonical_ray`. -/
theorem two_mode_coordinate {F : ℂ → ℂ} (hf : Continuous F) (h₀ : F 0=0)
    (hμ : C.lower ≠ C.upper)
    (hl : AnalyticOnNhd ℂ (fun z => stretch C.lower⁻¹ (F z)) (sector (-C.lowerAngle) C.lowerAngle))
    (hu : AnalyticOnNhd ℂ (fun z => stretch C.upper⁻¹ (F z)) (sector C.lowerAngle (2*π-C.lowerAngle)))
    {P G : ℝ} (hP : 0 ≤ P) (hG : ∀ z, ‖F z‖ ≤ G*(1+‖z‖^P))
    (hw : ∀ r : ℝ, 0<r → windingNumber (C.circleLoop F hf r) 0=1) :
    ∃ cₑ cₒ : ℝ, ∀ {r : ℝ}, 0 < r → ∀ θ ∈ Icc (-C.lowerAngle) (2*π-C.lowerAngle),
      F (r • unitPhase θ) =
        (r^(C.degree false 1)*cₑ) • (C.canonical false 1).value θ +
        (r^(C.degree true 1)*cₒ) • (C.canonical true 1).value θ := by
  let S := C.ofPhysical hf h₀ hl hu hP hG
  have H (t : ℝ) : S.traceLoop t=C.circleLoop F hf (Real.exp t) := by
    ext x;change F (Complex.exp (logPoint t _))=_;rw [exp_logPoint];rfl
  obtain ⟨a,b,he⟩ := S.two_modes hμ (fun t => (H t) ▸ hw _ (Real.exp_pos _))
  refine ⟨a,b,fun {r} hr θ hθ => ?_⟩
  rw [← C.theta_range] at hθ
  obtain ⟨x,rfl⟩ := hθ
  have hh := DFunLike.congr_fun (he (Real.log r)) x
  rw [H,Real.exp_log hr] at hh
  change F (r • unitPhase (C.theta x)) = (Real.exp (C.degree false 1*Real.log r)*a) • _ + (Real.exp (C.degree true 1*Real.log r)*b) • _ at hh
  simpa only [Transfer.loop,ContinuousMap.coe_mk,Real.rpow_def_of_pos hr,mul_comm (Real.log r)] using hh

end Muskat.Two.AngularCone
