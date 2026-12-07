module

public import Muskat.One.FlankTrace
public import Muskat.One.ScaleIntegral
public import Muskat.One.InteriorDistortion

@[expose] public section

/-! Scale-uniform bounds for the trace coefficient B and for the radial supremum. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- The singular reciprocal square weight in physical arclength coordinates. -/
def reciprocalTraceWeight (a : ℝ) : ℝ≥0∞ :=
  ∫⁻ x in {x : ℝ | 0 < |x| ∧ |x| < a}, ENNReal.ofReal ((x^2)⁻¹) * (ENNReal.ofReal (‖C.edgeDerivative x‖^2))⁻¹

/-- Integrating the shifted-shell estimate over all shell radii directly controls
the whole reciprocal weight by the inverse-square ray integral. -/
theorem reciprocalTraceWeight_le {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) :
    ∃ B > 0, ∃ r > 0, ∀ {a : ℝ}, 0 < a → a ≤ r →
      C.reciprocalTraceWeight a ≤ ENNReal.ofReal B * scaleIntegral C.F (apex g x₀) a := by
  obtain ⟨_,_,B,hB,r,hr,H⟩ := C.edge_shell_bounds hg hs
  refine ⟨2*B,by positivity,r,hr,?_⟩
  intro a ha har
  let V := {x : ℝ | 0 < |x| ∧ |x| < a}
  let J := Ioo 0 a
  let W (x : ℝ) := (ENNReal.ofReal (‖C.edgeDerivative x‖^2))⁻¹
  let k (y : ℝ) := ENNReal.ofReal ((y^3)⁻¹)
  let f (x y : ℝ) := (shell y).indicator W x * k y
  have hmW : Measurable W := (C.edgeDerivative_measurable.norm.pow_const 2).ennreal_ofReal.inv
  have hm (x y : ℝ) : x ∈ shell y ↔ -(2*y) ≤ x ∧ x ≤ 2*y ∧ y ≤ |x| := by
    change (_ ∧ _) ∧ _ ↔ _; tauto
  have hmf : Measurable (uncurry f) := by
    let A := {z : ℝ × ℝ | -(2*z.2) ≤ z.1 ∧ z.1 ≤ 2*z.2 ∧ z.2 ≤ |z.1|}
    have hme : MeasurableSet A := by dsimp [A]; measurability
    have hg : Measurable (fun z : ℝ × ℝ => A.indicator (W ∘ Prod.fst) z * k z.2) :=
      ((hmW.comp measurable_fst).indicator hme).mul (by unfold k; fun_prop)
    convert hg using 1
    funext ⟨x,y⟩
    by_cases h : x ∈ shell y
    · simp [uncurry,f,A, h, (hm x y).mp h]
    · simp [uncurry,f,A, h, mt (hm x y).mpr h]
  have hpoint {x : ℝ} (hx : x ∈ V) :
      ENNReal.ofReal ((x^2)⁻¹)*W x ≤ 2*∫⁻ y in J, f x y := by
    let v := |x|
    have hp : 0 < v := hx.1
    have hsub : Ioo (v/2) v ⊆ J := fun y hy => ⟨(half_pos hp).trans hy.1,hy.2.trans hx.2⟩
    have hlow : (∫⁻ y in Ioo (v/2) v, W x * ENNReal.ofReal ((v^3)⁻¹)) ≤ ∫⁻ y in J, f x y := by
      apply le_trans _ (lintegral_mono_set hsub)
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have hypos := (half_pos hp).trans hy.1
      have he : x ∈ shell y := ⟨abs_le.mp (by change v ≤ 2*y; linarith [hy.1]),hy.2.le⟩
      simp only [f,indicator_of_mem he,k]
      apply mul_le_mul_right
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (pow_pos hypos _) (pow_le_pow_left₀ hypos.le hy.2.le 3)
    rw [setLIntegral_const,Real.volume_Ioo] at hlow
    apply le_trans _ (mul_le_mul_right hlow 2)
    apply le_of_eq
    calc
      _ = W x * ENNReal.ofReal (2*((v^3)⁻¹*(v-v/2))) := by
        rw [mul_comm]
        congr 2
        dsimp only [v]; rw [← sq_abs x]; field_simp; ring
      _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),ENNReal.ofReal_mul (by positivity : 0 ≤ (v^3)⁻¹)]
        rw [ENNReal.ofReal_ofNat]; ac_rfl
  have hV : MeasurableSet V := (isOpen_lt continuous_const continuous_abs).measurableSet.inter
    (isOpen_lt continuous_abs continuous_const).measurableSet
  calc
    C.reciprocalTraceWeight a ≤ ∫⁻ x in V, 2*∫⁻ y in J, f x y := setLIntegral_mono' hV (fun _ hx => hpoint hx)
    _ = 2*∫⁻ x in V, ∫⁻ y in J, f x y := lintegral_const_mul' _ _ (by norm_num)
    _ ≤ 2*∫⁻ x, ∫⁻ y in J, f x y := mul_le_mul_right (lintegral_mono' Measure.restrict_le_self (le_refl _)) _
    _ = 2*∫⁻ y in J, ∫⁻ x, f x y := by rw [lintegral_lintegral_swap hmf.aemeasurable]
    _ ≤ 2*∫⁻ y in J, ENNReal.ofReal B * ENNReal.ofReal ((C.rayRadius y^2)⁻¹) := by
      apply mul_le_mul_right
      apply setLIntegral_mono' measurableSet_Ioo
      intro y hy
      have h := (H hy.1 (hy.2.le.trans har)).2
      have hmul := mul_le_mul_left h (k y)
      have hd : (∫⁻ x, f x y) = (∫⁻ x in shell y, W x) * k y := by
        simp only [f, mul_comm _ (k y)]
        rw [lintegral_const_mul' (k y) _ (show k y ≠ ⊤ from ENNReal.ofReal_ne_top), lintegral_indicator (shell_measurable y) W]
      rw [hd]
      apply hmul.trans_eq
      change ENNReal.ofReal (B*y^3/C.rayRadius y^2)*ENNReal.ofReal ((y^3)⁻¹) = _
      rw [mul_comm,← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hy.1.le 3)),← ENNReal.ofReal_mul hB.le]
      congr 1; field_simp [hy.1.ne']
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤2),mul_assoc]
      norm_num
      simp [scaleIntegral,rayRadius,pressureRay,C.tip,J]

/-- Every single radial ratio is controlled by one geometric octave of the
integral, with constants uniform down to the tip. -/
theorem radial_sup_le_integral {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ K > 0, ∃ r > 0, ∀ {a y : ℝ}, 0 < y → y ≤ a → a ≤ r →
      ENNReal.ofReal (y/C.rayRadius y^2) ≤ ENNReal.ofReal K * scaleIntegral C.F (apex g x₀) a := by
  obtain ⟨γ,hγ,B,hB,r,hr,hdec⟩ := C.rayRadius_decay hg hs
  refine ⟨2*B^2,by positivity,r,hr,?_⟩
  intro a y hy hya har
  let W (t : ℝ) := ENNReal.ofReal ((C.rayRadius t^2)⁻¹)
  have he : scaleIntegral C.F (apex g x₀) a = ∫⁻ t in Ioo 0 a, W t := by simp [scaleIntegral,W,rayRadius,pressureRay,C.tip]
  rw [he]
  have hpos (t : ℝ) (ht : 0 < t) : 0 < C.rayRadius t := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [ht.ne'] : -(t : ℂ)*Complex.I ≠ 0)))
  have hv := hpos y hy
  have H : (∫⁻ _ : ℝ in Ioo (y/2) y, ENNReal.ofReal ((B*C.rayRadius y)^2)⁻¹) ≤ ∫⁻ t in Ioo 0 a, W t := by
    apply le_trans _ (lintegral_mono_set (Ioo_subset_Ioo (half_pos hy).le hya))
    apply setLIntegral_mono' measurableSet_Ioo
    intro t ht
    have hp := (half_pos hy).trans ht.1
    have H := hdec t y hp ht.2.le (hya.trans har)
    have hq := Real.rpow_le_one (div_nonneg hp.le hy.le) ((div_le_one hy).mpr ht.2.le) hγ.le
    have hh : C.rayRadius t ≤ B*C.rayRadius y := by nlinarith [mul_le_mul_of_nonneg_left hq (mul_nonneg hB.le hv.le)]
    exact ENNReal.ofReal_le_ofReal (inv_anti₀ (sq_pos_of_pos (hpos t hp)) ((sq_le_sq₀ (hpos t hp).le (mul_pos hB hv).le).mpr hh))
  rw [setLIntegral_const,Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ ((B*C.rayRadius y)^2)⁻¹)] at H
  apply le_trans _ (mul_le_mul_right H _)
  rw [← ENNReal.ofReal_mul (by positivity : 0 ≤ 2*B^2)]
  apply le_of_eq; congr 1; field_simp; ring

end Muskat.Proof.CornerChart
