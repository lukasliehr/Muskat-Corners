module

public import Muskat.Analysis.WindingIntegral

@[expose] public section

/-! # The radial area identity with prescribed boundary winding -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory Metric Real unitInterval
open scoped Topology ContDiff
namespace Muskat.Proof

def diskBoundaryCurve (F : ℂ → ℂ) (hF : Continuous F) (c : ℂ) (R : ℝ) : C(I,ℂ) :=
  unitCurve (fun t => F (circleMap c R (2*π*t-π))) (hF.comp (by unfold circleMap; fun_prop))

/-- Radial Jacobian tests on a disk with the winding convention of the
paper. A radial density is written h(|w|²) and is constant near the pole. -/
def RadialDegreeLaw (F : ℂ → ℂ) (hF : Continuous F) (J : ℂ → ℝ) : Prop :=
  ∀ c : ℂ, ∀ R > 0, ∀ q : ℂ, ∀ ρ > 0, ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h →
    h =ᶠ[𝓝 0] (fun _ => h 0) → (∀ t ≥ ρ^2, h t = 0) →
    (∀ z ∈ sphere c R, ρ < ‖F z-q‖) →
    (∫ z in closedBall c R, h (‖F z-q‖^2)*J z) =
      (windingNumber (diskBoundaryCurve F hF c R) q : ℝ) * (∫ z : ℂ, h (‖z‖^2))

end Muskat.Proof
