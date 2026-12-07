module

public import Muskat.One.ChartNormal
public import Muskat.One.PinnedCap
public import Muskat.Analysis.Scale

@[expose] public section

/-! # The rescaled chart and its interior obstacle trace -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem scalePoint_scaledMap {y : ℝ} (hy : 0 < y) (z : ℂ) :
    scalePoint (C.F 0) (C.rayRadius y) (C.scaledMap y z) = C.F ((y:ℂ)*z) := by
  have hr : C.rayRadius y ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  simp only [scalePoint,scaledMap,Complex.real_smul]
  field_simp [Complex.ofReal_ne_zero.mpr hr]; abel

theorem scaledMap_into_graph
    (hbij : BijOn C.F {z : ℂ | z.im < 0} (below g)) {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z.im < 0) :
    C.scaledMap y z ∈ below (rescaleGraph g (C.F 0) (C.rayRadius y)) := by
  have hr : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  rw [below_rescaleGraph _ hr, C.scalePoint_scaledMap hy]
  exact hbij.mapsTo (by change ((y:ℂ)*z).im < 0; simp [Complex.mul_im]; exact mul_neg_of_pos_of_neg hy hz)

theorem diskObstacle_harmonic_in_completion {e s : ℝ} {D : Set ℂ} (hD : IsOpen D)
    (v : DiskObstacle e s (capSource D hD.measurableSet)) :
    HarmonicOnNhd v.value ((↑(pinDomain e) : Set ℂ) ∩ D) := by
  let U := (↑(pinDomain e) : Set ℂ) ∩ D
  have ho : IsOpen U := (pinDomain e).isOpen.inter hD
  have H := v.equation.mono (show U ⊆ pinDomain e from inter_subset_left)
  apply harmonic_of_weakLap_zero ho v.continuous.continuousOn
  intro φ hφ
  rw [H φ hφ]
  apply integral_congr_ae
  filter_upwards [self_mem_ae_restrict ho.measurableSet,ae_restrict_of_ae v.source_bounds,
    ae_restrict_of_ae (capSource_ae D hD.measurableSet)] with z hz hs he
  rw [indicator_of_notMem (show z ∉ ball (0:ℂ) (5/2) \ D from fun h => h.2 hz.2)] at he
  rw [show v.source z=0 from hs.1.antisymm' (hs.2.trans_eq he)]
  rfl

theorem scaled_obstacle_positive_harmonic
    (hbij : BijOn C.F {z : ℂ | z.im < 0} (below g)) {y : ℝ} (hy : 0 < y)
    {e s : ℝ} (he : e ≤ 1/2) {D : Set ℂ} (hD : IsOpen D)
    (hinc : below (rescaleGraph g (C.F 0) (C.rayRadius y)) ⊆ D)
    (v : DiskObstacle e s (capSource D hD.measurableSet)) {z : ℂ} (hz : z.im < 0)
    (hR : ‖C.scaledMap y z‖ < 5/2) (hpos : 0 < v.value (C.scaledMap y z)) :
    HarmonicAt (v.value ∘ C.scaledMap y) z := by
  have hn : e < ‖C.scaledMap y z‖ := by
    by_contra! h
    have H := v.boundary _ (fun h' => h.not_gt h'.1)
    rw [capLift_inner s (h.trans he)] at H
    exact hpos.ne' H
  exact harmonicAt_comp_analytic (diskObstacle_harmonic_in_completion hD v _ ⟨⟨hn,hR⟩,
    hinc (C.scaledMap_into_graph hbij hy hz)⟩) (C.scaledMap_analytic hy _ hz)

end Muskat.Proof.CornerChart
