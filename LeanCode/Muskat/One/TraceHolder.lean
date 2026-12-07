module

public import Muskat.One.TraceWeights
public import Muskat.One.TraceCutoffs

@[expose] public section

/-! # The trace moment, the exterior cost, and the reciprocal stretch -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

/-- Hölder in the form needed for the inner trace integral. The cubed
moment is bounded by the squared exterior cost times the reciprocal weight. -/
theorem weighted_trace_holder {μ : Measure ℝ} {w h m : ℝ → ℝ≥0∞}
    (hw : Measurable w) (hh : Measurable h) (hm : Measurable m)
    (hm₀ : ∀ᵐ u ∂μ, m u ≠ 0 ∧ m u ≠ ⊤) :
    (∫⁻ u, w u*h u ∂μ)^3 ≤
      (∫⁻ u, w u*h u^(3/2:ℝ)*m u ∂μ)^2 * (∫⁻ u, w u*(m u^2)⁻¹ ∂μ) := by
  let A (u : ℝ) := w u*h u^(3/2:ℝ)*m u
  let B (u : ℝ) := w u*(m u^2)⁻¹
  have hA : Measurable A := (hw.mul (hh.pow_const _)).mul hm
  have hB : Measurable B := hw.mul (hm.pow_const 2).inv
  have H := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := (3/2:ℝ)) (q := (3:ℝ))
    (Real.holderConjugate_iff.mpr ⟨by norm_num,by norm_num⟩)
    (f := fun u => A u^(2/3:ℝ)) (g := fun u => B u^(1/3:ℝ))
    (hA.pow_const _).aemeasurable (hB.pow_const _).aemeasurable
  have he : (∫⁻ u, w u*h u ∂μ) = ∫⁻ u, A u^(2/3:ℝ)*B u^(1/3:ℝ) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [hm₀] with u hu
    dsimp only [A,B]
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤2/3),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤2/3),
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0:ℝ)≤1/3),
      ← ENNReal.rpow_mul,show (3/2:ℝ)*(2/3)=1 by norm_num,ENNReal.rpow_one]
    have h₁ : w u^(2/3:ℝ)*w u^(1/3:ℝ) = w u := by
      rw [← ENNReal.rpow_add_of_nonneg (2/3:ℝ) (1/3:ℝ) (by norm_num) (by norm_num),show (2/3:ℝ)+1/3=1 by norm_num,ENNReal.rpow_one]
    have h₂ : m u^(2/3:ℝ)*((m u^2)⁻¹)^(1/3:ℝ) = 1 := by
      rw [ENNReal.inv_rpow,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,show (↑(2:ℕ):ℝ)*(1/3)=2/3 by norm_num]
      exact ENNReal.mul_inv_cancel ((ENNReal.rpow_pos (pos_iff_ne_zero.mpr hu.1) hu.2).ne') (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hu.2)
    calc
      w u*h u = (w u^(2/3:ℝ)*w u^(1/3:ℝ))*h u*(m u^(2/3:ℝ)*((m u^2)⁻¹)^(1/3:ℝ)) := by rw [h₁,h₂,mul_one]
      _ = _ := by ac_rfl
  simp only [Pi.mul_apply] at H
  rw [← he] at H
  simp_rw [← ENNReal.rpow_mul] at H
  norm_num at H
  apply (pow_le_pow_left' H 3).trans_eq
  rw [mul_pow,← ENNReal.rpow_natCast,← ENNReal.rpow_mul,← ENNReal.rpow_natCast,← ENNReal.rpow_mul]
  norm_num [A,B]

end Muskat.Proof
