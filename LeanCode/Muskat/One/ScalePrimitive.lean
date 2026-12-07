module

public import Muskat.One.PreterminalLoads
public import Muskat.One.SampleAmplification

@[expose] public section

/-! # The primitive of the inverse-square ray weight -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def rayWeight (y : ℝ) := (C.rayRadius y^2)⁻¹
def rayPrimitive (y : ℝ) := ∫ x in 0..y, C.rayWeight x

theorem rayRadius_positive {y : ℝ} (hy : 0 < y) : 0 < C.rayRadius y :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))

theorem rayWeight_measurable : Measurable C.rayWeight := by
  have hc : Continuous C.rayRadius := by unfold rayRadius; fun_prop
  exact (hc.pow 2).measurable.inv

theorem rayWeight_continuousAt {y : ℝ} (hy : 0 < y) : ContinuousAt C.rayWeight y := by
  have hc : Continuous C.rayRadius := by unfold rayRadius; fun_prop
  exact (hc.pow 2).continuousAt.inv₀ (pow_ne_zero _ (C.rayRadius_positive hy).ne')

theorem rayPrimitive_eq {y : ℝ} (hy : 0 ≤ y) :
    C.rayPrimitive y = (scaleIntegral C.F (apex g x₀) y).toReal := by
  unfold rayPrimitive
  rw [intervalIntegral.integral_of_le hy,← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have H := integral_eq_lintegral_of_nonneg_ae (μ := volume.restrict (Ioo 0 y))
    (ae_of_all _ (fun x => inv_nonneg.mpr (sq_nonneg (C.rayRadius x)))) C.rayWeight_measurable.aestronglyMeasurable
  simpa only [rayWeight,scaleIntegral,rayRadius,pressureRay,C.tip] using H

theorem rayWeight_integrable {y : ℝ} (hy : 0 < y) (hi : scaleIntegral C.F (apex g x₀) y < ⊤) :
    IntervalIntegrable C.rayWeight volume 0 y := by
  apply positive_interval_integrable C.rayWeight_measurable (fun _ _ => inv_nonneg.mpr (sq_nonneg _)) hy
  simpa only [rayWeight,rayRadius,scaleIntegral,pressureRay,C.tip] using hi

theorem rayPrimitive_deriv {y : ℝ} (hy : 0 < y) (hi : scaleIntegral C.F (apex g x₀) y < ⊤) :
    HasDerivAt C.rayPrimitive (C.rayWeight y) y :=
  intervalIntegral.integral_hasDerivAt_right (C.rayWeight_integrable hy hi)
    C.rayWeight_measurable.stronglyMeasurable.stronglyMeasurableAtFilter (C.rayWeight_continuousAt hy)

theorem rayPrimitive_pos {y : ℝ} (hy : 0 < y) (hi : scaleIntegral C.F (apex g x₀) y < ⊤) :
    0 < C.rayPrimitive y := by
  have hInt := C.rayWeight_integrable hy hi
  rw [rayPrimitive,intervalIntegral.integral_of_le hy.le]
  apply (integral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x => inv_nonneg.mpr (sq_nonneg (C.rayRadius x)))) hInt.1).mpr
  have hm : MeasurableSet (Function.support C.rayWeight) :=
    C.rayWeight_measurable (measurableSet_singleton (0:ℝ)).compl
  change 0 < (volume.restrict (Ioc 0 y)) (Function.support C.rayWeight)
  rw [Measure.restrict_apply hm]
  have he : Function.support C.rayWeight ∩ Ioc 0 y = Ioc 0 y := inter_eq_right.mpr
    (fun x hx => inv_ne_zero (pow_ne_zero _ (C.rayRadius_positive hx.1).ne'))
  rw [he,Real.volume_Ioc,sub_zero]
  exact ENNReal.ofReal_pos.mpr hy

theorem rayPrimitive_double {y : ℝ} (hy : 0 < y) (hi : scaleIntegral C.F (apex g x₀) (2*y) < ⊤) :
    C.rayPrimitive (2*y) ≤ 2*(1+C.slopeBound : ℝ)^2*C.rayPrimitive y := by
  let L : ℝ := 1+C.slopeBound
  have hL : 0 < L := by dsimp [L]; positivity
  have hyy : y ≤ 2*y := by linarith
  have H₂ := C.rayWeight_integrable (show 0<2*y by linarith) hi
  have H₁ : IntervalIntegrable C.rayWeight volume 0 y := H₂.mono_set (by
    simp only [uIcc_of_le hy.le,uIcc_of_le (by linarith : 0 ≤ 2*y)]; exact Icc_subset_Icc_right hyy)
  have hc : IntervalIntegrable (fun x => C.rayWeight (2*x)) volume 0 y := by
    simpa [mul_div_cancel_left₀] using H₂.comp_mul_left (c := (2:ℝ))
  have h := intervalIntegral.integral_mono_on hy.le hc (H₁.const_mul (L^2)) (fun x hx => by
    rcases hx.1.eq_or_lt with he | hx'
    · subst x; simp [rayWeight,rayRadius]
    have hpos := C.rayRadius_positive hx'
    have hpos' := C.rayRadius_positive (by linarith : 0 < 2*x)
    have hrad := (C.rayRadius_bounds hx').2.trans
      (mul_le_mul_of_nonneg_left ((C.rayDepth_strictMono.monotoneOn hx'.le (by linarith : 0 ≤ 2*x) (by linarith)).trans
        (C.rayRadius_bounds (by linarith : 0 < 2*x)).1) hL.le)
    change C.rayRadius x ≤ L*C.rayRadius (2*x) at hrad
    change (C.rayRadius (2*x)^2)⁻¹ ≤ L^2*(C.rayRadius x^2)⁻¹
    field_simp [hpos.ne',hpos'.ne']
    exact (sq_le_sq₀ hpos.le (mul_nonneg hL.le hpos'.le)).mpr hrad |>.trans_eq (by ring))
  rw [intervalIntegral.integral_comp_mul_left _ (by norm_num : (2:ℝ) ≠ 0),mul_zero,smul_eq_mul,
    intervalIntegral.integral_const_mul] at h
  change _ ≤ 2*L^2*C.rayPrimitive y
  change (2:ℝ)⁻¹*C.rayPrimitive (2*y) ≤ L^2*C.rayPrimitive y at h
  linarith

end Muskat.Proof.CornerChart
