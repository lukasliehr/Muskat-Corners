module

public import Muskat.One.ChartNormal
public import Muskat.One.TraceWeights
public import Muskat.One.ScalePrimitive

@[expose] public section

/-! # The reciprocal-stretch weight after normalization of a ray level -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

def traceCore (a : ℝ) : Set ℝ := {u | 0 < |u| ∧ |u| < a}

theorem measurableSet_traceCore (a : ℝ) : MeasurableSet (traceCore a) :=
  ((isOpen_lt continuous_const continuous_abs).inter (isOpen_lt continuous_abs continuous_const)).measurableSet

theorem scale_core_integral {f : ℝ → ℝ≥0∞} (hf : Measurable f) {y : ℝ} (hy : 0 < y) (a : ℝ) :
    (∫⁻ u in traceCore a, f (y*u)) = ENNReal.ofReal y⁻¹ * ∫⁻ z in traceCore (y*a), f z := by
  let k := (traceCore (y*a)).indicator f
  have he (u : ℝ) : (traceCore a).indicator (fun u => f (y*u)) u = k (y • u) := by
    have H : y*u ∈ traceCore (y*a) ↔ u ∈ traceCore a := by
      change 0 < |y*u| ∧ |y*u| < y*a ↔ _
      rw [abs_mul,abs_of_pos hy]
      simp only [traceCore,mem_setOf_eq,mul_pos_iff_of_pos_left hy,mul_lt_mul_iff_right₀ hy]
    by_cases h : u ∈ traceCore a
    · simp [k,smul_eq_mul,h,H.mpr h]
    · simp [k,smul_eq_mul,h,mt H.mp h]
  rw [← lintegral_indicator (measurableSet_traceCore a),← lintegral_indicator (measurableSet_traceCore (y*a))]
  simp_rw [he]
  change (∫⁻ u : ℝ, k (y • u)) = ENNReal.ofReal y⁻¹ * ∫⁻ z, k z
  rw [← lintegral_map (hf.indicator (measurableSet_traceCore _)) (measurable_const_smul y),
    Measure.map_addHaar_smul volume hy.ne',lintegral_smul_measure]
  simp [abs_of_pos (inv_pos.mpr hy),k]

namespace CornerChart
variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def scaledReciprocalWeight (y a : ℝ) : ℝ≥0∞ :=
  ∫⁻ u in traceCore a, ENNReal.ofReal ((u^2)⁻¹) * (ENNReal.ofReal (‖C.scaledEdge y u‖^2))⁻¹

theorem scaledReciprocalWeight_eq {y : ℝ} (hy : 0 < y) (a : ℝ) :
    C.scaledReciprocalWeight y a = ENNReal.ofReal (C.rayRadius y^2/y)*C.reciprocalTraceWeight (y*a) := by
  let R := C.rayRadius y
  have hr : 0 < R := C.rayRadius_positive hy
  let f (z : ℝ) := ENNReal.ofReal ((z^2)⁻¹) * (ENNReal.ofReal (‖C.edgeDerivative z‖^2))⁻¹
  have hf : Measurable f := ((measurable_id.pow_const 2).inv.ennreal_ofReal).mul
    ((C.edgeDerivative_measurable.norm.pow_const 2).ennreal_ofReal.inv)
  have he (u : ℝ) : ENNReal.ofReal ((u^2)⁻¹) * (ENNReal.ofReal (‖C.scaledEdge y u‖^2))⁻¹ =
      ENNReal.ofReal (R^2)*f (y*u) := by
    let m := ‖C.edgeDerivative (y*u)‖
    have hnorm : ‖C.scaledEdge y u‖^2 = (y/R)^2*m^2 := by
      simp only [scaledEdge,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
        abs_of_pos (C.rayRadius_positive hy)]
      change (y*m/R)^2=(y/R)^2*m^2; ring
    rw [hnorm,ENNReal.ofReal_mul (sq_nonneg _),ENNReal.mul_inv
      (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (div_pos hy hr))).ne')
      (Or.inl ENNReal.ofReal_ne_top),← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos (div_pos hy hr))]
    change ENNReal.ofReal _*(ENNReal.ofReal _*(ENNReal.ofReal (m^2))⁻¹) =
      ENNReal.ofReal (R^2)*(ENNReal.ofReal _*(ENNReal.ofReal (m^2))⁻¹)
    rw [← mul_assoc,← mul_assoc,← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 2; field_simp [hy.ne',hr.ne']
  unfold scaledReciprocalWeight
  simp_rw [he]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,scale_core_integral hf hy,← mul_assoc,
    ← ENNReal.ofReal_mul (sq_nonneg _)]
  rfl

/-- After normalization at y, the cost parameter for all the inner
flanks is bounded by the rescaled pressure integral. -/
theorem scaledWeight_control {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) :
    ∃ B > 0, ∃ Y > 0, ∀ {y a : ℝ}, 0 < y → y ≤ Y → 0 < a → a ≤ 1 →
      C.scaledReciprocalWeight y a ≤ ENNReal.ofReal (B*(C.rayRadius y^2/y)) * scaleIntegral C.F (apex g x₀) (2*y) := by
  obtain ⟨B,hB,Y,hY,H⟩ := C.reciprocalTraceWeight_le hg hs
  refine ⟨B,hB,Y,hY,?_⟩
  intro y a hy hyY ha ha'
  have h := H (mul_pos hy ha) ((mul_le_of_le_one_right hy.le ha').trans hyY)
  have hmono : scaleIntegral C.F (apex g x₀) (y*a) ≤ scaleIntegral C.F (apex g x₀) (2*y) :=
    lintegral_mono_set (Ioo_subset_Ioo_right (by nlinarith [mul_le_of_le_one_right hy.le ha']))
  rw [C.scaledReciprocalWeight_eq hy]
  calc
    _ ≤ ENNReal.ofReal (C.rayRadius y^2/y)*(ENNReal.ofReal B*scaleIntegral C.F (apex g x₀) (2*y)) :=
      mul_le_mul_right (h.trans (mul_le_mul_right hmono _)) _
    _ = _ := by rw [ENNReal.ofReal_mul hB.le]; ac_rfl

end CornerChart
end Muskat.Proof
