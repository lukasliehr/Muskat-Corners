module

public import Muskat.One.ExteriorCollar
public import Muskat.One.PinRemoval
public import Muskat.Analysis.Submean

@[expose] public section

/-! The fixed cap and the exterior collar for the actual variational disk obstacle. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem capSource_completion_ae {D : Set ℂ} (hD : IsOpen D) {ρ : ℝ} (hρ : ρ < 5/2) :
    (⇑(capSource (capCompletion D ρ) (capCompletion_open hD ρ).measurableSet)) =ᵐ[volume]
      (capCompletion D ρ)ᶜ.indicator (fun _ => (1:ℝ)) := by
  filter_upwards [capSource_ae (capCompletion D ρ) _] with z hz
  rw [hz]
  by_cases h : z ∈ capCompletion D ρ
  · simp [h]
  · have H : z ∈ ball 0 (5/2) := mem_ball_zero_iff.mpr ((le_of_not_gt (fun he => h (Or.inr he))).trans_lt hρ)
    simp [h,H]

theorem diskObstacle_cap_floor {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : 2*ρ < 1) :
    ∃ κ > 0, ∀ {D : Set ℂ} (hD : IsOpen D) {e s : ℝ} (_he : e ≤ 2*ρ)
      (V : DiskObstacle e s (capSource (capCompletion D (2*ρ)) (capCompletion_open hD _).measurableSet)),
      ∀ w ∈ sphere (0 : ℂ) 1, s*κ ≤ V.value w := by
  obtain ⟨κ,hκ,hcap⟩ := cap_uniform_floor (show 0 < 2*ρ by positivity) hρ1
  refine ⟨κ,hκ,?_⟩
  intro D hD e s he V
  let A := {w : ℂ | 2*ρ < ‖w‖ ∧ ‖w‖ < 5/2}
  have ho : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hsub : A ⊆ pinDomain e := fun _ h => ⟨he.trans_lt h.1,h.2⟩
  have hw : WeakLap A V.value 0 := by
    intro φ hφ
    rw [V.equation.mono hsub φ hφ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae V.source_bounds,
      ae_restrict_of_ae (capSource_completion_ae hD (show 2*ρ < 5/2 by linarith))] with w hw hs hb
    have H := hs.2
    rw [hb,indicator_of_notMem (show w ∉ (capCompletion D (2*ρ))ᶜ from fun h =>
      h (Or.inr hw.1))] at H
    rw [le_antisymm H hs.1, Pi.zero_apply]
  apply hcap V.continuous.continuousOn (harmonic_of_weakLap_zero ho V.continuous.continuousOn hw)
    (fun w _ => (V.bounds w).1) _
  intro w hw
  rw [V.boundary w (fun h => hw.not_lt h.2),capLift_outer s hw]

theorem diskObstacle_collar_uniform (L : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {g : ℝ → ℝ} (hg : LipschitzWith L g), ∀ {ρ e s : ℝ}, 0 < ρ → 0 ≤ e → e ≤ 1/2 → 2*ρ < 5/2 → s ≤ δ*ρ^2/4 →
      ∀ V : DiskObstacle e s (capSource (capCompletion (below g) (2*ρ))
        (capCompletion_open (isOpen_below hg.continuous) _).measurableSet),
      (∀ w, e < ‖w‖ → ‖w‖ < ρ → V.value w ≤ δ*‖w‖^2) →
      ∀ q : ℂ, ‖q‖ < ρ → 0 < V.value q → q.im-g q.re < η*‖q‖ := by
  obtain ⟨δ,hδ,H⟩ := pinned_exterior_collar_uniform L hη
  refine ⟨δ,hδ,?_⟩
  intro g hg ρ e s hρ he he₁ hρ' hsmall V hΘ
  refine H hg hρ he hρ' hsmall V.continuous (fun z hz => ?_) (fun w => (V.bounds w).2) hΘ V.equation ?_
  · rw [V.boundary z (fun h => hz.not_gt h.1), capLift_inner s (hz.trans he₁)]
  · filter_upwards [V.positive_source,capSource_completion_ae (isOpen_below hg.continuous) hρ'] with z hz hb
    exact fun hp => (hz hp).trans hb

theorem diskObstacle_collar {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {ρ e s : ℝ}, 0 < ρ → 0 ≤ e → e ≤ 1/2 → 2*ρ < 5/2 → s ≤ δ*ρ^2/4 →
      ∀ V : DiskObstacle e s (capSource (capCompletion (below g) (2*ρ))
        (capCompletion_open (isOpen_below hg.continuous) _).measurableSet),
      (∀ w, e < ‖w‖ → ‖w‖ < ρ → V.value w ≤ δ*‖w‖^2) →
      ∀ q : ℂ, ‖q‖ < ρ → 0 < V.value q → q.im-g q.re < η*‖q‖ := by
  obtain ⟨δ,hδ,H⟩ := diskObstacle_collar_uniform L hη
  exact ⟨δ,hδ,fun hρ he he₁ hρ' => H hg hρ he he₁ hρ'⟩

end Muskat.Proof
