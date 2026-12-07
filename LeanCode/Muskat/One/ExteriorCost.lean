module

public import Muskat.One.ScalarTrace

@[expose] public section

/-! # The uniform exterior trace-cost estimate for a normalized graph -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

/-- The weighted normal flux controls the energy required to support the
inner trace on the two exterior flanks. The core radius and the constants
are chosen before the load, the pin and the normalized chart scale. -/
def ExteriorCostEstimate {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) (hg : Continuous g) : Prop :=
  ∃ δ ∈ Ioc (0:ℝ) 1, ∃ a₀ > 0, ∀ {a : ℝ}, (ha : 0 < a) → a ≤ a₀ →
    ∃ r ∈ Ioc (0:ℝ) a, ∃ B ≥ 0, ∃ D ≥ 0, ∃ Y > 0,
    ∀ {y e s : ℝ}, y ∈ Ioc 0 Y → e ∈ Ioo (0:ℝ) ((1/16:ℝ)/4) →
      0 ≤ s → s ≤ δ*(1/16:ℝ)^2/4 →
      let b := capSource (capCompletion (C.scaledFluid y) (2*(1/16)))
        (capCompletion_open (C.scaledFluid_open hg y) _).measurableSet
      ∀ V : DiskObstacle e s b,
      (∀ z : ℂ, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) →
      innerTraceCost (fun u : ℝ => V.value (C.scaledMap y (u:ℂ))) (fun u => ‖C.scaledEdge y u‖) r ≤
        B*(C.exteriorFlux ha y V.value+D*s^2)

end Muskat.Proof
