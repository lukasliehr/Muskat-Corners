module

public import Muskat.One.ExteriorArea
public import Muskat.One.PinnedSections
public import Muskat.One.BlowupData

@[expose] public section

/-! The weighted exterior area controls the actual edge stretching cost on the inner diameter. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof.CornerChart

def physicalWeight {g : ℝ → ℝ} {x₀ : ℝ} (D : CornerChart g x₀) (hg : Continuous g)
    {a : ℝ} (ha : 0 < a) (V : ℂ → ℝ) (p : ℂ) : ℝ≥0∞ :=
  let E := D.reflectedEquiv hg
  (E '' exteriorRect a).indicator (fun z => ENNReal.ofReal ((exteriorWeight ha (E.symm z))^2 *
    (gradientPair V V z + V z))) p

theorem physicalWeight_measurable {g : ℝ → ℝ} {x₀ : ℝ} (D : CornerChart g x₀) (hg : Continuous g)
    {a : ℝ} (ha : 0 < a) {V : ℂ → ℝ} (hv : Measurable V) : Measurable (physicalWeight D hg ha V) := by
  let E := D.reflectedEquiv hg
  exact (((((exteriorWeight_measurable ha).comp E.symm.continuous.measurable).pow_const 2).mul
    ((gradientPair_measurable V).add hv)).ennreal_ofReal).indicator
    (E.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (measurableSet_exteriorRect a))

theorem physicalWeight_on_chart {g : ℝ → ℝ} {x₀ : ℝ} (D : CornerChart g x₀) (hg : Continuous g)
    {a : ℝ} (ha : 0 < a) (V : ℂ → ℝ) {w : ℂ} (hw : w ∈ exteriorRect a) :
    physicalWeight D hg ha V (D.reflectedMap w) =
      ENNReal.ofReal ((exteriorWeight ha w)^2 * (gradientPair V V (D.reflectedMap w) + V (D.reflectedMap w))) := by
  let E := D.reflectedEquiv hg
  change (E '' exteriorRect a).indicator (fun z => ENNReal.ofReal ((exteriorWeight ha (E.symm z))^2*(gradientPair V V z+V z))) (E w) = _
  rw [indicator_of_mem (mem_image_of_mem E hw),E.symm_apply_apply]; rfl

theorem area_eq_physicalWeight {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) {y a : ℝ}
    (hy : 0 < y) (ha : 0 < a) {L : ℝ≥0} (hg : LipschitzWith L g) (V : ℂ → ℝ) :
    let G := rescaleGraph g (C.F 0) (C.rayRadius y)
    let hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy)
    (∫⁻ p, physicalWeight (C.scaledChart hy) hG.continuous ha V p) = C.exteriorArea hy ha V := by
  intro G hG
  let D := C.scaledChart hy
  let E := D.reflectedEquiv hG.continuous
  let f (z : ℂ) := ENNReal.ofReal ((exteriorWeight ha (E.symm z))^2*(gradientPair V V z+V z))
  change (∫⁻ p, (E '' exteriorRect a).indicator f p) = _
  have hm : MeasurableSet (E '' exteriorRect a) := E.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr (measurableSet_exteriorRect a)
  rw [lintegral_indicator hm]
  change (∫⁻ p in D.reflectedMap '' exteriorRect a, f p) = _
  rw [D.reflected_area hG (measurableSet_exteriorRect a) (fun _ hw => hw.2)]
  apply lintegral_congr
  intro w
  have he : E.symm (D.reflectedMap w) = w := E.symm_apply_apply w
  have hd : (D.F : ℂ → ℂ) = C.scaledMap y := funext (C.scaledChart_apply hy)
  simp only [f,he,hd,←ENNReal.ofReal_mul (sq_nonneg _)]
  congr 1; ring

/-- Traces on the graph are controlled by the weighted exterior area with constants
and core radius uniform in the normalized chart scale, load and pin. -/
theorem exterior_area_controls_trace {x₀ : ℝ} {S : OneFluid} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ B > 0, ∃ Y > 0, ∀ {a : ℝ} (ha : 0 < a), a ≤ 1 → ∃ r ∈ Ioc (0:ℝ) a,
      ∀ {y e s δ : ℝ} (hy : 0 < y), y ≤ Y → e ∈ Ioo (0:ℝ) (1/64) → δ ≤ 1 →
      ∀ {b : RealField} (V : DiskObstacle e s b), (∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1) →
      (∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) →
      let G := rescaleGraph (S.f 0) (C.F 0) (C.rayRadius y)
      (∀ p : ℂ, ‖p‖ < 1/16 → 0 < V.value p → p.im-G p.re < (1/8)*‖p‖) →
      let Ξ := (C.scaledChart hy).reflectedMap
      (∀ w ∈ upperRect (4*a) 0, ‖Ξ w‖ < 1/64) →
      (∀ w ∈ exteriorRect a, w.re = 0 → V.value (Ξ w) = 0) →
      ENNReal.ofReal (innerTraceCost (fun u : ℝ => V.value (C.scaledMap y (u:ℂ)))
        (fun u => ‖C.scaledEdge y u‖) r) ≤ ENNReal.ofReal B*C.exteriorArea hy ha V.value := by
  obtain ⟨Q,hQ,Y,hY,Hlift⟩ := C.vertical_lift_control hC hs
  have hQp : 0 < Q := by linarith
  let A := 1+(C.slopeBound:ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨L,hL⟩ := S.lipschitz
  refine ⟨A*Q^2,mul_pos hA (sq_pos_of_pos hQp),Y,hY,?_⟩
  intro a ha ha₁
  let r := a/Q
  have hr : 0 < r := div_pos ha hQp
  have hr' : r ≤ a := div_le_self ha.le hQ
  refine ⟨r,⟨hr,hr'⟩,?_⟩
  intro y e s δ hy hyy he hδ b V hb H G hfar Ξ hR hZ
  let D := C.scaledChart hy
  let hG : LipschitzWith L G := rescale_lipschitz hL _ (C.rayRadius_positive hy)
  let P (u : ℝ) := C.scaledMap y (u:ℂ)
  let h (u : ℝ) := V.value (P u)
  let m := C.scaledEdge y
  let f := physicalWeight D hG.continuous ha V.value
  let weight (u : ℝ) := ENNReal.ofReal (h u^(3/2:ℝ)/u^2)
  have hf : Measurable f := physicalWeight_measurable D hG.continuous ha V.continuous.measurable
  let fQ (p : ℂ) := ENNReal.ofReal (Q^2)*f p
  have hcost (u : ℝ) (hu : u ∈ traceCore r) : weight u ≤ verticalMass fQ (P u).re := by
    have hu' : |u| ≤ 1 := (hu.2.le.trans hr').trans ha₁
    have hua : |u| ≤ a := hu.2.le.trans hr'
    have hQr : Q*|u| < a := by
      have hh := (lt_div_iff₀ hQp).mp (show |u| < a/Q from hu.2)
      linarith
    have hpu : 0 < ‖P u‖ := norm_pos_iff.mpr (C.scaledMap_ne_zero hy (Complex.ofReal_ne_zero.mpr (abs_pos.mp hu.1)))
    have huRect : (u:ℂ) ∈ upperRect (4*a) 0 := by
      change -(4*a) ≤ u ∧ u ≤ 4*a ∧ 0 ≤ (0:ℝ) ∧ (0:ℝ) ≤ 4*a
      have h := abs_le.mp hua
      exact ⟨by linarith, by linarith,le_rfl,by positivity⟩
    have hpEq : Ξ (u:ℂ) = P u := (D.reflectedMap_on_real u).trans (C.scaledChart_apply hy _)
    have hpr : ‖P u‖ < 1/64 := hpEq ▸ hR u huRect
    have hpG : (P u).im = G (P u).re := by simpa only [D,C.scaledChart_apply hy] using D.real_boundary u
    let T := ‖P u‖/4
    have hE := pinned_vertical_section he hδ V hb H hfar hpu hpr hpG
    let U := Ioo (0:ℝ) T
    have hu2 := sq_pos_of_ne_zero (abs_pos.mp hu.1)
    have hw : weight u = ENNReal.ofReal ((u^2)⁻¹)*ENNReal.ofReal ((h u)^(3/2:ℝ)) := by
      unfold weight
      rw [←ENNReal.ofReal_mul (inv_nonneg.mpr hu2.le),div_eq_mul_inv,mul_comm]
    rw [hw]
    apply (mul_le_mul' le_rfl hE).trans
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply (setLIntegral_mono' (s := U) measurableSet_Ioo (g := fun t => fQ (P u+(t:ℂ)*Complex.I)) _).trans
      (lintegral_vertical_segment_le _ _ _)
    intro t ht
    let p := P u+(t:ℂ)*Complex.I
    obtain ⟨w,hwi,hwN,hwp⟩ := Hlift hy hyy hu.1 hu' t ht.1 (by dsimp [U,T] at ht; linarith [ht.2])
    have hNa : ‖w‖ < a := hwN.trans_lt hQr
    have hxa := (Complex.abs_re_le_norm w).trans hNa.le
    have hw : w ∈ exteriorRect a := ⟨⟨by linarith [(abs_le.mp hxa).1], by linarith [(abs_le.mp hxa).2],
      hwi.le,by linarith [(Complex.abs_im_le_norm w), abs_of_pos hwi]⟩,hwi⟩
    change Ξ w = p at hwp
    have hf' : f p = ENNReal.ofReal ((exteriorWeight ha w)^2*(gradientPair V.value V.value p+V.value p)) := by
      rw [←hwp]; exact physicalWeight_on_chart D hG.continuous ha V.value hw
    change ENNReal.ofReal ((u^2)⁻¹)*ENNReal.ofReal (gradientPair V.value V.value p+V.value p) ≤ ENNReal.ofReal (Q^2)*f p
    rw [hf',←ENNReal.ofReal_mul (inv_nonneg.mpr hu2.le),←ENNReal.ofReal_mul (sq_nonneg Q)]
    apply ENNReal.ofReal_le_ofReal
    by_cases hz : w.re = 0
    · have hV : V.value p = 0 := hwp ▸ hZ w hw hz
      simp [at_zero_gradientPair (fun w => (V.bounds w).1) hV,hV]
    have hχ : traceCutoff a ha w.re = 1 := traceCutoff_one ha (by linarith)
    rw [exteriorWeight,hχ,←mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (gradientPair_nonneg ..) (V.bounds p).1)
    have hsq := (sq_le_sq₀ (abs_nonneg w.re) (mul_nonneg hQp.le (abs_nonneg u))).mpr ((Complex.abs_re_le_norm w).trans hwN)
    rw [sq_abs,mul_pow,sq_abs] at hsq
    rw [div_pow,one_pow,mul_one_div,inv_eq_one_div,div_le_div_iff₀ hu2 (sq_pos_of_ne_zero hz)]
    linarith
  have hmono : Monotone (fun u : ℝ => (P u).re) := by
    have h := D.boundary_strictMono.monotone
    simpa only [D,C.scaledChart_apply hy] using h
  have HG := projected_trace_mass (measurableSet_traceCore r) (C.scaledEdge_ae hL hy) hmono hA.le
    (C.scaledEdge_norm_le_re hL hy) (measurable_const.mul hf) hcost
  have harea : (∫⁻ p, f p) = C.exteriorArea hy ha V.value := C.area_eq_physicalWeight hy ha hL V.value
  change _ ≤ ENNReal.ofReal A*(∫⁻ p, ENNReal.ofReal (Q^2)*f p) at HG
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,harea,←mul_assoc,←ENNReal.ofReal_mul hA.le] at HG
  refine le_trans ?_ HG
  change ENNReal.ofReal (∫ u in traceCore r, h u^(3/2:ℝ)*‖m u‖/u^2) ≤ _
  by_cases hi : IntegrableOn (fun u => h u^(3/2:ℝ)*‖m u‖/u^2) (traceCore r)
  · rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun u => div_nonneg
      (mul_nonneg (rpow_nonneg (V.bounds _).1 _) (norm_nonneg _)) (sq_nonneg _)))]
    apply le_of_eq (lintegral_congr _)
    intro u
    change ENNReal.ofReal (h u^(3/2:ℝ)*‖m u‖/u^2) = ENNReal.ofReal ‖m u‖*ENNReal.ofReal (h u^(3/2:ℝ)/u^2)
    rw [← ENNReal.ofReal_mul (norm_nonneg _)]; congr 1; ring
  · rw [integral_undef hi,ENNReal.ofReal_zero]; exact bot_le

end Muskat.Proof.CornerChart
