module

public import Muskat.One.ScalePrimitive

@[expose] public section

/-! # Logarithmic divergence of the terminal ray weight -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof.CornerChart

theorem logarithmic_weight_diverges {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) {r : ℝ}
    (hr : 0 < r) (hi : ∀ y > 0, scaleIntegral C.F (apex g x₀) y < ⊤) :
    (∫⁻ y in Ioo 0 r, ENNReal.ofReal (C.rayWeight y/C.rayPrimitive y)) = ⊤ := by
  let I := C.rayPrimitive
  let f (y : ℝ) := C.rayWeight y/I y
  have hp (y : ℝ) (hy : 0 < y) : 0 < I y := C.rayPrimitive_pos hy (hi y hy)
  have hc : ContinuousOn f (Ioi 0) := fun y hy =>
    ((C.rayWeight_continuousAt hy).div (C.rayPrimitive_deriv hy (hi y hy)).continuousAt (hp y hy).ne').continuousWithinAt
  have hn (y : ℝ) (hy : 0 < y) : 0 ≤ f y := div_nonneg (inv_nonneg.mpr (sq_nonneg _)) (hp y hy).le
  by_contra hf
  have hInt : IntervalIntegrable f volume 0 r := by
    apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le).mpr
    refine ⟨(hc.mono Ioo_subset_Ioi_self).aestronglyMeasurable measurableSet_Ioo,hasFiniteIntegral_iff_enorm.mpr ?_⟩
    apply lt_of_eq_of_lt _ (lt_top_iff_ne_top.mpr hf)
    apply lintegral_congr_ae
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with y hy
    exact Real.enorm_eq_ofReal (hn y hy.1)
  have h₀ : Tendsto I (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · apply (inverseRadius_tail C hr (hi r hr)).congr'
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
      exact (C.rayPrimitive_eq (le_of_lt (show 0<y from hy))).symm
    · exact eventually_of_mem self_mem_nhdsWithin hp
  have hlog := Real.tendsto_log_nhdsGT_zero.comp h₀
  let A := ∫ x in 0..r, f x
  have H : ∀ᶠ y in 𝓝[>] 0, y ∈ Ioo 0 r ∧ log (I y) < log (I r)-A := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr),hlog (eventually_lt_atBot (log (I r)-A))] with y h₁ h₂ h₃
    exact ⟨⟨h₁,h₂⟩,h₃⟩
  obtain ⟨y,hy,hsmall⟩ := H.exists
  have h₁ : IntervalIntegrable f volume 0 y := hInt.mono_set (by
    simp only [uIcc_of_le hr.le,uIcc_of_le hy.1.le]; exact Icc_subset_Icc_right hy.2.le)
  have h₂ := h₁.symm.trans hInt
  have hdiff : (∫ t in y..r, f t) = log (I r)-log (I y) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ h₂
    intro x hx
    rw [uIcc_of_le hy.2.le] at hx
    exact (C.rayPrimitive_deriv (hy.1.trans_le hx.1) (hi _ (hy.1.trans_le hx.1))).log (hp _ (hy.1.trans_le hx.1)).ne'
  have sum := intervalIntegral.integral_add_adjacent_intervals h₁ h₂
  have hnon : 0 ≤ ∫ x in 0..y, f x := by
    rw [intervalIntegral.integral_of_le hy.1.le]
    apply integral_nonneg_of_ae
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioc] with x hx using hn x hx.1
  change _ = A at sum
  linarith

end Muskat.Proof.CornerChart
