module

public import Muskat.Analysis.Halfplane

@[expose] public section

/-! A scale-independent completion and a uniform lower bound on the comparison circle. -/

noncomputable section

open Set Metric Filter InnerProductSpace Real
open scoped Topology

namespace Muskat.Proof

/-- The forcing is localized near the apex, leaving a complete outer annulus harmonic. -/
def capCompletion (D : Set ℂ) (ρ : ℝ) : Set ℂ := D ∪ {w | ρ < ‖w‖}

theorem capCompletion_open {D : Set ℂ} (hD : IsOpen D) (ρ : ℝ) : IsOpen (capCompletion D ρ) :=
  hD.union (isOpen_lt continuous_const continuous_norm)

theorem subset_capCompletion (D : Set ℂ) (ρ : ℝ) : D ⊆ capCompletion D ρ := subset_union_left

theorem capCompletion_near {D : Set ℂ} (ρ : ℝ) :
    capCompletion D ρ ∩ closedBall 0 ρ = D ∩ closedBall 0 ρ := by
  ext w
  simp only [capCompletion,mem_inter_iff,mem_union,mem_setOf_eq,mem_closedBall,dist_zero_right]
  grind

/-- The logarithmic minorant is uniform over all inner graphs and all pin radii. -/
theorem annular_cap_minorant {ρ R s : ℝ} (hρ : 0 < ρ) (hR : ρ < R)
    {u : ℂ → ℝ} (hc : ContinuousOn u {w | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ R})
    (hu : HarmonicOnNhd u {w | ρ < ‖w‖ ∧ ‖w‖ < R})
    (hInner : ∀ w : ℂ, ‖w‖ = ρ → 0 ≤ u w)
    (hOuter : ∀ w : ℂ, ‖w‖ = R → s ≤ u w)
    {w : ℂ} (hw : ρ < ‖w‖) (hw' : ‖w‖ < R) :
    (s/(Real.log R-Real.log ρ))*(Real.log ‖w‖-Real.log ρ) ≤ u w := by
  let A := {w : ℂ | ρ < ‖w‖ ∧ ‖w‖ < R}
  have ho : IsOpen A := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hb : Bornology.IsBounded A := (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
    (fun z hz => mem_ball_zero_iff.mpr hz.2)
  have hcl : closure A ⊆ {w : ℂ | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ R} :=
    closure_minimal (fun z (hz : ρ < ‖z‖ ∧ ‖z‖ < R) => (show ρ ≤ ‖z‖ ∧ ‖z‖ ≤ R from ⟨hz.1.le,hz.2.le⟩))
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  let v (z : ℂ) := (s/(Real.log R-Real.log ρ))*(Real.log ‖z‖-Real.log ρ)
  have hv : HarmonicOnNhd v A := fun z hz =>
    (((AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z) analyticAt_id
      (norm_pos_iff.mp (hρ.trans hz.1))).sub (harmonicAt_const _)).const_smul (c := s/(Real.log R-Real.log ρ)))
  have cv : ContinuousOn v (closure A) := continuousOn_const.mul
    ((continuous_norm.continuousOn.log (fun z hz => (hρ.trans_le (hcl hz).1).ne')).sub continuousOn_const)
  apply boundedHarmonicComparison_of_harmonic cv hv A ho hb Subset.rfl _ (hc.mono hcl) hu _ w ⟨hw,hw'⟩
  intro z hz
  have hc' := hcl (frontier_subset_closure hz)
  have hnot := (ho.frontier_eq ▸ hz : z ∈ closure A \ A).2
  rcases hc'.1.lt_or_eq with hi | hi
  · have he := hc'.2.eq_of_not_lt (fun hf => hnot ⟨hi,hf⟩)
    simpa [v,he,sub_ne_zero.mpr (Real.log_lt_log hρ hR).ne'] using hOuter z he
  · simpa [v,hi.symm] using hInner z hi.symm

theorem cap_uniform_floor {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ κ > 0, ∀ {s : ℝ} {u : ℂ → ℝ}, ContinuousOn u {w | ρ ≤ ‖w‖ ∧ ‖w‖ ≤ 5/2} →
      HarmonicOnNhd u {w | ρ < ‖w‖ ∧ ‖w‖ < 5/2} →
      (∀ w : ℂ, ‖w‖ = ρ → 0 ≤ u w) → (∀ w : ℂ, ‖w‖ = 5/2 → s ≤ u w) →
      ∀ w ∈ sphere (0 : ℂ) 1, s*κ ≤ u w := by
  have hR : ρ < 5/2 := by linarith
  refine ⟨(-Real.log ρ)/(Real.log (5/2)-Real.log ρ),div_pos (neg_pos.mpr (Real.log_neg hρ hρ1))
    (sub_pos.mpr (Real.log_lt_log hρ hR)),?_⟩
  intro s u hc hu hi ho w hw
  have he : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
  have H := annular_cap_minorant hρ hR hc hu hi ho (w := w) (he ▸ hρ1)
    (he ▸ (by norm_num : (1 : ℝ) < 5/2))
  rw [he, Real.log_one, zero_sub] at H
  exact (by ring : s*(-Real.log ρ/(Real.log (5/2)-Real.log ρ)) =
    s/(Real.log (5/2)-Real.log ρ)*(-Real.log ρ)) ▸ H

end Muskat.Proof
