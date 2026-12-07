module

public import Muskat.One.ChartHomeomorph
public import Muskat.One.FreeParameter
public import Muskat.One.Sector

@[expose] public section

/-! # Analyticity at released points and the fixed interval after immediate release -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- Every strictly lifted point of the graph is real analytic. -/
theorem released_analytic (S : OneFluid) {t x : ℝ} (ht : 0 < t)
    (hgap : S.f 0 x < S.f t x) : AnalyticAt ℝ (S.f t) x := by
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  let g := S.f t
  have hg : LipschitzWith L g := graph_lipschitz S hL ht.le
  have hb : ∀ y, |g y| ≤ H+t := height_abs_bound S hH ht.le
  obtain ⟨F, hF₀, hbij, hFa, _, _, hgraph, _⟩ :=
    exists_normalized_pressure_chart hg hb (S.pressure t ht.le) x
  exact released_analytic_of_parameter S ht hgap (a := 0) (by simpa using hF₀) hFa
    F.continuous.continuousOn hbij.mapsTo hgraph

/-- The gap itself determines a real interval on which the released graph is
analytic. The same Lipschitz bound controls the two graph increments. -/
theorem analytic_on_gap_interval (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t x : ℝ} (ht : 0 < t) (hgap : S.f 0 x < S.f t x) :
    AnalyticOnNhd ℝ (S.f t) (closedBall x ((S.f t x - S.f 0 x) / (4*(L+1 : ℝ)))) := by
  intro y hy
  have hy' := (le_div_iff₀ (by positivity)).mp (mem_closedBall.mp hy)
  have h₀ := (le_abs_self _).trans (show |S.f 0 y - S.f 0 x| ≤ L * dist y x from hL.dist_le_mul y x)
  have ht' := (neg_abs_le (S.f t y - S.f t x)).trans' (neg_le_neg ((graph_lipschitz S hL ht.le).dist_le_mul y x))
  apply released_analytic S ht
  change -(L * dist y x) ≤ S.f t y - S.f t x at ht'
  nlinarith [dist_nonneg (x := y) (y := x), mul_nonneg L.coe_nonneg (dist_nonneg (x := y) (y := x))]

/-- Every postrelease graph is analytic at the initial apex. -/
theorem analytic_after_release (S : OneFluid) {t x : ℝ} (hT : S.releaseTime x < t) :
    AnalyticAt ℝ (S.f t) x := released_analytic S ((releaseTime_nonneg S x).trans_lt hT)
      (strict_lift_after_release S hT)

/-- If the apex releases at zero, there is one neighborhood on which all
positive-time graphs are analytic. -/
theorem fixed_analytic_interval (S : OneFluid) {x mL mR : ℝ}
    (hs : InitialSides (S.f 0) x mL mR) (hT : S.releaseTime x = 0) :
    ∃ a b : ℝ, x ∈ Ioo a b ∧ ∀ t > 0, AnalyticOnNhd ℝ (S.f t) (Ioo a b) := by
  obtain ⟨δ,hδ,hd⟩ := hs.1
  refine ⟨x-δ,x+δ,⟨by linarith,by linarith⟩,fun t ht y hy => ?_⟩
  have hra : AnalyticAt ℝ (S.f t) y := by
    rcases lt_trichotomy y x with h | rfl | h
    · have hset : y ∈ Ioo (x-δ) x ∪ Ioo x (x+δ) := Or.inl ⟨hy.1,h⟩
      have hdiff := (hd.differentiableOn (by simp)).differentiableAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hset)
      exact released_analytic S ht (strict_lift_of_differentiable S le_rfl ht hdiff)
    · exact analytic_after_release S (hT ▸ ht)
    · have hset : y ∈ Ioo (x-δ) x ∪ Ioo x (x+δ) := Or.inr ⟨h,hy.2⟩
      have hdiff := (hd.differentiableOn (by simp)).differentiableAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hset)
      exact released_analytic S ht (strict_lift_of_differentiable S le_rfl ht hdiff)
  exact hra

end Muskat.Proof
