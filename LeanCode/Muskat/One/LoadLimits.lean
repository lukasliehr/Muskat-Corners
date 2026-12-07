module

public import Muskat.One.RayFormula

@[expose] public section

/-! # The short-ray limit and continuity from earlier loads -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

/-- Approaching the tip along the pressure coordinate realizes the supremum
in the definition of the load factor, even when the supremum is infinite. -/
theorem rayRatio_limit (S : OneFluid) {x₀ t : ℝ} (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) :
    Tendsto (fun y : ℝ => ENNReal.ofReal (potential S.p t (pressureRay F y) / y))
      (𝓝[>] 0) (𝓝 (loadFactor S F t)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp hl
    obtain ⟨hyp,hlt⟩ := lt_iSup_iff.mp hy
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hyp)] with z hz hzy
    apply hlt.trans_le
    exact ENNReal.ofReal_le_ofReal (rayRatio_antitone S ht hF hz hyp (le_of_lt (show z < y from hzy)))
  · intro l hl
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
    exact (ray_load_le S F t hy).trans_lt hl

/-- Positive-time convexity makes each fixed spatial potential continuous in time. -/
theorem continuousAt_potential_time (S : OneFluid) (z : ℂ) {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s => potential S.p s z) t := by
  have H := (potential_convex S z).continuousOn_interior
  rw [interior_Ici] at H
  exact (H t ht).continuousAt (Ioi_mem_nhds ht)

/-- At every positive time the load factor equals the limit of the earlier
load factors. This includes an infinite terminal value. -/
theorem loadFactor_left_limit (S : OneFluid) (F : ℂ → ℂ) {T : ℝ} (hT : 0 < T) :
    Tendsto (loadFactor S F) (𝓝[<] T) (𝓝 (loadFactor S F T)) := by
  apply tendsto_order.mpr
  constructor
  · intro l hl
    obtain ⟨y,hy⟩ := lt_iSup_iff.mp hl
    obtain ⟨hyp,hlt⟩ := lt_iSup_iff.mp hy
    have hc := ENNReal.continuous_ofReal.continuousAt.comp
      ((continuousAt_potential_time S (pressureRay F y) hT).div_const y)
    have H := hc.eventually (Ioi_mem_nhds hlt)
    filter_upwards [H.filter_mono (nhdsWithin_le_nhds (s := Iio T))] with s hs
    exact lt_of_lt_of_le hs (ray_load_le S F s hyp)
  · intro l hl
    filter_upwards [self_mem_nhdsWithin (a := T) (s := Iio T),
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with t ht ht0
    exact (loadFactor_mono S F (le_of_lt (show 0<t from ht0)) hT.le (le_of_lt (show t<T from ht))).trans_lt hl

end Muskat.Proof
