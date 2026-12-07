module

public import Muskat.One.ObstacleComparison

@[expose] public section

/-! # Removal of the central pin by a logarithmic comparison -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

/-- The area load of the completed domain. Only the part in the outer disk
is used by the variational problem. -/
def capSource (D : Set ℂ) (hD : MeasurableSet D) : RealField :=
  (memLp_indicator_const (μ := volume) 2 (measurableSet_ball.diff hD).nullMeasurableSet (1:ℝ)
    (Or.inr (measure_ne_top_of_subset (s := ball (0:ℂ) (5/2)) sdiff_subset
      (measure_ball_lt_top.ne)))).toLp ((ball 0 (5/2) \ D).indicator fun _ => 1)

theorem capSource_ae (D : Set ℂ) (hD : MeasurableSet D) :
    (⇑(capSource D hD)) =ᵐ[volume] ((ball 0 (5/2) \ D).indicator fun _ => (1:ℝ)) :=
  MemLp.coeFn_toLp _

theorem capSource_range (D : Set ℂ) (hD : MeasurableSet D) :
    ∀ᵐ z ∂(volume : Measure ℂ), capSource D hD z ∈ Icc 0 1 := by
  filter_upwards [capSource_ae D hD] with z hz
  rw [hz]; by_cases h : z ∈ ball 0 (5/2) \ D <;> simp [h]

def pinLog (e s : ℝ) (z : ℂ) := s*(Real.log (5/2)-Real.log ‖z‖)/(Real.log (5/2)-Real.log e)

theorem DiskObstacle.remove_pin {e s : ℝ} (he : 0 < e) (he₁ : e ≤ 1/2) (hs : 0 ≤ s)
    {b : RealField} (v : DiskObstacle e s b) (w : DiskObstacle (-1) s b) {z : ℂ} (hz : z ∈ pinDomain e) :
    v.value z ≤ w.value z ∧ w.value z ≤ v.value z + pinLog e s z := by
  let U := pinDomain e
  have hb : Bornology.IsBounded (↑U : Set ℂ) := (pinDomain_compact e).isBounded.subset subset_closure
  have hU : (↑U : Set ℂ) ⊆ pinDomain (-1) := fun x hx => ⟨by linarith [norm_nonneg x],hx.2⟩
  have heR : e < 5/2 := by linarith
  have hd : 0 < Real.log (5/2)-Real.log e := sub_pos.mpr (Real.log_lt_log he heR)
  have hc : ContinuousOn (pinLog e s) (closure (↑U : Set ℂ)) :=
    (continuousOn_const.mul (continuousOn_const.sub (continuous_norm.continuousOn.log
      (fun x hx => (he.trans_le (pinDomain_bounds hx).1).ne')))).div_const _
  have har : HarmonicOnNhd (pinLog e s) (↑U : Set ℂ) := by
    intro x hx
    have H := ((harmonicAt_const (Real.log (5/2))).sub (AnalyticAt.harmonicAt_log_norm
      (f := fun z : ℂ => z) analyticAt_id (norm_pos_iff.mp (he.trans hx.1)))).const_smul
      (c := s/(Real.log (5/2)-Real.log e))
    apply (harmonicAt_congr_nhds (f₂ := fun z : ℂ => s/(Real.log (5/2)-Real.log e) *
      (Real.log (5/2)-Real.log ‖z‖)) ?_).mpr H
    exact Eventually.of_forall (fun z => by unfold pinLog; ring)
  have hn (x : ℂ) (hx : x ∈ U) : 0 ≤ pinLog e s x :=
    div_nonneg (mul_nonneg hs (sub_nonneg.mpr (Real.log_le_log (he.trans hx.1) hx.2.le))) hd.le
  have boundary (x : ℂ) (hx : x ∈ frontier (↑U : Set ℂ)) :
      v.value x ≤ w.value x ∧ w.value x ≤ v.value x + pinLog e s x := by
    have hnot := (U.isOpen.frontier_eq ▸ hx : x ∈ closure (↑U : Set ℂ) \ ↑U).2
    rw [v.boundary x hnot]
    rcases pinDomain_frontier hx with hi | ho
    · rw [capLift_inner s (hi ▸ he₁),pinLog,hi,mul_div_cancel_right₀ _ hd.ne',zero_add]
      exact w.bounds x
    · have hnot' : x ∉ pinDomain (-1) := fun h => (ho ▸ h.2).false
      rw [w.boundary x hnot',capLift_outer s ho,pinLog,ho,sub_self,mul_zero,zero_div,add_zero]
      exact ⟨le_rfl,le_rfl⟩
  refine ⟨?_,w.compare v U.isOpen hb hU Subset.rfl hc har hn (fun x hx => (boundary x hx).2) z hz⟩
  simpa only [add_zero] using v.compare w U.isOpen hb Subset.rfl hU (B := fun _ => 0)
    continuousOn_const (harmonicOnNhd_const _) (fun _ _ => le_rfl)
    (fun x hx => (boundary x hx).1.trans_eq (add_zero _).symm) z hz

theorem pinLog_tendsto_zero (s : ℝ) (z : ℂ) :
    Tendsto (fun e => pinLog e s z) (𝓝[>] 0) (𝓝 0) := by
  have hd : Tendsto (fun e => Real.log (5/2)-Real.log e) (𝓝[>] 0) atTop := by
    apply Filter.tendsto_atTop.mpr
    intro M
    filter_upwards [Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (Real.log (5/2)-M))] with e he
    linarith
  exact tendsto_const_nhds.div_atTop hd

end Muskat.Proof
