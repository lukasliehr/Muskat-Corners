module

public import Muskat.One.GraphReflection
public import Muskat.One.ChartNormal
public import Muskat.Analysis.Scale

@[expose] public section

/-! Reflection and far-edge clearance on a scale-normalized chart. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def scaleHomeomorph {y : ℝ} (hy : 0 < y) : ℂ ≃ₜ ℂ :=
  (Homeomorph.smulOfNeZero y hy.ne').trans (C.F.trans ((Homeomorph.addRight (-(C.F 0))).trans
    (Homeomorph.smulOfNeZero (C.rayRadius y)⁻¹ (inv_ne_zero (show C.rayRadius y ≠ 0 from
      norm_ne_zero_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne (by simp [hy.ne']))))))))

theorem scaleHomeomorph_apply {y : ℝ} (hy : 0 < y) (z : ℂ) : C.scaleHomeomorph hy z = C.scaledMap y z := by
  change (C.rayRadius y)⁻¹ • (C.F (y•z)+ -(C.F 0)) = _
  simp [scaledMap, Complex.real_smul,div_eq_mul_inv,sub_eq_add_neg,mul_comm] <;> ring

/-- The normalized chart is itself a graph chart, including its boundary values
and the identical analytic-derivative cone. -/
def scaledChart {y : ℝ} (hy : 0 < y) : CornerChart (rescaleGraph g (C.F 0) (C.rayRadius y)) 0 := by
  let R := C.rayRadius y
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne (by simp [hy.ne'])))
  let E := C.scaleHomeomorph hy
  have he : (E : ℂ → ℂ) = C.scaledMap y := funext (C.scaleHomeomorph_apply hy)
  refine ⟨E,?_,he ▸ C.scaledMap_analytic hy,?_,?_,C.slopeBound,?_⟩
  · rw [show E 0 = C.scaledMap y 0 from C.scaleHomeomorph_apply hy _]
    simp [scaledMap,apex,rescaleGraph, C.tip]; rfl
  · intro u
    rw [show E u = C.scaledMap y u from C.scaleHomeomorph_apply hy _]
    change ((C.F ((y:ℂ)*u)-C.F 0)/(R:ℂ)).im =
      (g ((C.F 0).re+R*((C.F ((y:ℂ)*u)-C.F 0)/(R:ℂ)).re)-(C.F 0).im)/R
    rw [Complex.div_ofReal_re,Complex.div_ofReal_im,mul_div_cancel₀ _ hR.ne',Complex.sub_re,
      Complex.sub_im,add_sub_cancel,←Complex.ofReal_mul,C.real_boundary]
  · intro w hw
    rw [he,C.scaledMap_deriv hy hw,Complex.div_ofReal_re]
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    exact div_pos (mul_pos hy (C.deriv_re _ (by simp [Complex.mul_im]; exact mul_neg_of_pos_of_neg hy hw))) hR
  · intro w hw
    rw [he,C.scaledMap_deriv hy hw,Complex.div_ofReal_re,Complex.div_ofReal_im]
    simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero,
      abs_div,abs_of_pos (show 0 < C.rayRadius y from hR),abs_mul,abs_of_pos hy]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right (show 0 < C.rayRadius y from hR),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (C.deriv_slope _ (by
      simp [Complex.mul_im]; exact mul_neg_of_pos_of_neg hy hw)) hy.le

theorem scaledChart_apply {y : ℝ} (hy : 0 < y) (z : ℂ) : (C.scaledChart hy).F z = C.scaledMap y z :=
  C.scaleHomeomorph_apply hy z

theorem scaled_reflection_apply {y : ℝ} (hy : 0 < y) (z : ℂ) :
    (C.scaledChart hy).reflectedMap z =
      (C.reflectedMap ((y:ℂ)*z)-C.F 0)/(C.rayRadius y : ℂ) := by
  have hR : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne (by simp [hy.ne'])))
  rw [reflectedMap,C.scaledChart_apply hy]
  set w := C.F ((y : ℂ)*conj z)
  have he : C.reflectedMap ((y:ℂ)*z) = graphReflection g w := by simp [reflectedMap,w]
  rw [he]
  change graphReflection (rescaleGraph g (C.F 0) (C.rayRadius y)) ((w-C.F 0)/(C.rayRadius y : ℂ)) =
    (graphReflection g w-C.F 0)/(C.rayRadius y : ℂ)
  apply Complex.ext
  · simp [graphReflection,Complex.div_ofReal_re]
  · simp only [graphReflection,rescaleGraph,Complex.div_ofReal_re,Complex.div_ofReal_im,
      Complex.sub_re,Complex.sub_im,mul_div_cancel₀ _ hR.ne',add_sub_cancel,C.tip]
    dsimp [apex]
    field_simp; ring

theorem scaled_reflected_clearance {mL mR : ℝ} (hs : InitialSides g x₀ mL mR) {L : ℝ≥0}
    (hg : LipschitzWith L g) (hmap : BijOn C.F {z | z.im < 0} (below g))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ k > 0, ∃ Y > 0, ∀ {y : ℝ} (hy : 0 < y), y ≤ Y → ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ 1 →
      η*‖w‖ ≤ w.im → let q := (C.scaledChart hy).reflectedMap w
      k*‖q‖ ≤ q.im - rescaleGraph g (C.F 0) (C.rayRadius y) q.re := by
  obtain ⟨k,hk,Y,hY,H⟩ := C.reflected_clearance hs hg hmap hη hη1
  refine ⟨k,hk,Y,hY,?_⟩
  intro y hy hyr w hw hw₁ hwη
  have hR : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne (by simp [hy.ne'])))
  have hn : ‖(y:ℂ)*w‖ = y*‖w‖ := by rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
  have hi : ((y:ℂ)*w).im = y*w.im := by simp [Complex.mul_im]
  have h := H (w := (y:ℂ)*w) (hn ▸ mul_pos hy hw)
    (hn ▸ (mul_le_of_le_one_right hy.le hw₁).trans hyr) (by rw [hn,hi]; nlinarith [mul_le_mul_of_nonneg_left hwη hy.le])
  dsimp only
  rw [C.scaled_reflection_apply hy,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,
    Complex.div_ofReal_im,Complex.div_ofReal_re,rescaleGraph,mul_div_cancel₀ _ hR.ne',Complex.sub_re,
    Complex.sub_im,add_sub_cancel,← sub_div,← mul_div_assoc,div_le_div_iff_of_pos_right hR]
  linarith

end Muskat.Proof.CornerChart
