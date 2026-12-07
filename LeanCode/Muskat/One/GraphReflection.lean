module

public import Muskat.One.InteriorClearance
public import Muskat.One.PinnedCap

@[expose] public section

/-! Vertical reflection of the graph and conformal change of variables on the exterior. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof

def graphReflection (g : ℝ → ℝ) (z : ℂ) : ℂ := ⟨z.re,2*g z.re-z.im⟩

theorem graphReflection_involutive (g : ℝ → ℝ) : Involutive (graphReflection g) := fun w =>
  Complex.ext rfl (by dsimp [graphReflection]; ring)

def graphReflectionHomeomorph {g : ℝ → ℝ} (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun := graphReflection g
  invFun := graphReflection g
  left_inv := graphReflection_involutive g
  right_inv := graphReflection_involutive g
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk ((continuous_const.mul (hg.comp Complex.continuous_re)).sub Complex.continuous_im))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp
    (Complex.continuous_re.prodMk ((continuous_const.mul (hg.comp Complex.continuous_re)).sub Complex.continuous_im))

theorem graphReflection_lipschitz {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    LipschitzWith (2+2*L) (graphReflection g) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [dist_eq_norm,dist_eq_norm]
  have H := Complex.norm_le_abs_re_add_abs_im (graphReflection g z-graphReflection g w)
  have he : (graphReflection g z-graphReflection g w).im = 2*(g z.re-g w.re)-(z-w).im := by
    simp [graphReflection,Complex.sub_im]; ring
  rw [he] at H
  have Hs := abs_sub (2*(g z.re-g w.re)) (z-w).im
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at Hs
  have Hx := Complex.abs_re_le_norm (z-w)
  have Hy := Complex.abs_im_le_norm (z-w)
  have Hf := hg.dist_le_mul z.re w.re
  simp only [Real.dist_eq] at Hf
  change |z.re-w.re| ≤ _ at Hx
  change _ ≤ |z.re-w.re|+_ at H
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left Hx L.coe_nonneg]

/-- Reflection preserves area exactly, by its action on each vertical section. -/
theorem graphReflection_volume {g : ℝ → ℝ} (hg : Measurable g) :
    MeasurePreserving (graphReflection g) (volume : Measure ℂ) volume := by
  let T (p : ℝ × ℝ) := (p.1,2*g p.1-p.2)
  have hT : Measurable T := measurable_fst.prodMk ((measurable_const.mul (hg.comp measurable_fst)).sub measurable_snd)
  have hp : MeasurePreserving T (volume : Measure (ℝ × ℝ)) volume := by
    refine ⟨hT,?_⟩
    ext A hA
    rw [Measure.map_apply hT hA, Measure.volume_eq_prod,Measure.prod_apply (hA.preimage hT),Measure.prod_apply hA]
    apply lintegral_congr
    intro x
    have H := (measurePreserving_add_left (volume : Measure ℝ) (2*g x)).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
    have h := H.measure_preimage (s := Prod.mk x ⁻¹' A) ((hA.preimage (measurable_const.prodMk measurable_id)).nullMeasurableSet)
    simpa [T, Function.comp_def,sub_eq_add_neg,Set.preimage_preimage] using h
  exact (Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd).comp
    (hp.comp Complex.volume_preserving_equiv_real_prod)

theorem det_complexScalar (a : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ a).restrictScalars ℝ).det = ‖a‖^2 := by
  rw [← Complex.normSq_eq_norm_sq,← Algebra.norm_complex_apply,Algebra.norm_apply]
  change LinearMap.det _ = LinearMap.det _
  congr 1
  ext h
  change h*a = a*h
  exact mul_comm _ _

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- Upper-sector parametrization of the physical exterior. -/
def reflectedMap (w : ℂ) := graphReflection g (C.F (conj w))

theorem reflectedMap_on_real (u : ℝ) : C.reflectedMap u = C.F u := by
  apply Complex.ext <;> simp [reflectedMap,graphReflection,C.real_boundary,two_mul]

theorem reflectedMap_gap (w : ℂ) :
    (C.reflectedMap w).im - g (C.reflectedMap w).re = g (C.F (conj w)).re - (C.F (conj w)).im := by
  dsimp [reflectedMap,graphReflection]; ring

/-- The area density in a reflected conformal chart is the square of the
interior derivative, without any loss from the graph shear. -/
theorem reflected_area {L : ℝ≥0} (hg : LipschitzWith L g) {U : Set ℂ} (hU : MeasurableSet U)
    (hpos : ∀ w ∈ U, 0 < w.im) (f : ℂ → ℝ≥0∞) :
    (∫⁻ x in C.reflectedMap '' U, f x) =
      ∫⁻ w in U, ENNReal.ofReal (‖deriv C.F (conj w)‖^2) * f (C.reflectedMap w) := by
  let J := graphReflection g
  let K := Complex.conjLIE.toHomeomorph
  have hJ : MeasurePreserving J (volume : Measure ℂ) volume := graphReflection_volume hg.continuous.measurable
  have hJemb : MeasurableEmbedding J := (graphReflectionHomeomorph hg.continuous).toMeasurableEquiv.measurableEmbedding
  have hK : MeasurePreserving K (volume : Measure ℂ) volume := Complex.conjLIE.measurePreserving
  have hKU : MeasurableSet (K '' U) := K.toMeasurableEquiv.measurableEmbedding.measurableSet_image.mpr hU
  have hd {w : ℂ} (hw : w ∈ K '' U) : w.im < 0 := by
    obtain ⟨z,hz,rfl⟩ := hw; exact neg_lt_zero.mpr (hpos z hz)
  have hpart := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hKU
    (fun z hz => ((C.analytic z (hd hz)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    C.F.injective.injOn (fun x => f (J x))
  have HE : C.reflectedMap '' U = J '' (C.F '' (K '' U)) := by rw [image_image,image_image]; rfl
  rw [HE,←hJ.setLIntegral_comp_emb hJemb f, hpart]
  simp only [det_complexScalar,abs_pow,abs_norm]
  exact (hK.setLIntegral_comp_emb K.toMeasurableEquiv.measurableEmbedding (fun x => ENNReal.ofReal (‖deriv C.F x‖^2)*f (J (C.F x))) U).symm

/-- Positivity of the exterior pinned obstacle is excluded wherever the parameter
makes a fixed angle with its real boundary. -/
theorem reflected_clearance {mL mR : ℝ} (hs : InitialSides g x₀ mL mR) {L : ℝ≥0}
    (hg : LipschitzWith L g) (hmap : BijOn C.F {z | z.im < 0} (below g))
    {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ k > 0, ∃ r > 0, ∀ {w : ℂ}, 0 < ‖w‖ → ‖w‖ ≤ r → η*‖w‖ ≤ w.im →
      k*‖C.reflectedMap w-C.F 0‖ ≤ (C.reflectedMap w).im-g (C.reflectedMap w).re := by
  obtain ⟨_,_,K,hK,r₁,hr₁,hR⟩ := C.rayRadius_comparable hg.continuous hs
  obtain ⟨A,hA,r₂,hr₂,hI⟩ := C.halfDisk_radius_upper hg.continuous hs
  obtain ⟨B,hB,hH⟩ := nontangential_harnack hη hη1
  let N := 1+(C.slopeBound : ℝ)
  let L' := (2+2*(L:ℝ))
  have hN : 0 < N := by dsimp [N]; positivity
  have hL : 0 < L' := by dsimp [L']; positivity
  let k := η/(12*L'*A*K*N*B)
  have hk : 0 < k := by dsimp [k]; positivity
  refine ⟨k,hk,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro w hy hyr hw
  let y := ‖w‖
  let c := -(y : ℂ)*Complex.I
  let z := conj w
  have hz : z.im < 0 := by change -w.im < 0; linarith [mul_pos hη hy]
  have hzn : ‖z‖ = y := Complex.norm_conj w
  have hci : c.im < 0 := by simp [c,show 0<y from hy]
  have H := hH (h := fun w => (deriv C.F w).re) (fun w hw => (C.analytic.deriv _ hw).harmonicAt_re)
    (fun w hw => (C.deriv_re _ hw).le) hy z hzn.le (by change η*‖w‖ ≤ - -w.im; rwa [neg_neg])
  have hD := C.deriv_slope c hci
  have hG := Complex.norm_le_abs_re_add_abs_im (deriv C.F c)
  rw [abs_of_pos (C.deriv_re c hci)] at hG
  have HH : ‖deriv C.F c‖ ≤ N*(B*(deriv C.F z).re) := by
    change (deriv C.F c).re ≤ _ at H
    dsimp [N]; nlinarith [mul_le_mul_of_nonneg_left H C.slopeBound.coe_nonneg]
  have hΛ := (hR y hy (hyr.trans (min_le_left _ _))).2
  have hM := hI y hy (hyr.trans (min_le_right _ _)) z hz.le hzn.le
  have hfixed : graphReflection g (C.F 0) = C.F 0 := by rw [C.tip]; apply Complex.ext <;> simp [graphReflection,apex,two_mul]
  have hJ := (graphReflection_lipschitz hg).dist_le_mul (C.F z) (C.F 0)
  rw [hfixed,dist_eq_norm,dist_eq_norm] at hJ
  change ‖C.reflectedMap w-C.F 0‖ ≤ L'*‖C.F z-C.F 0‖ at hJ
  have hmax : ‖C.reflectedMap w-C.F 0‖ ≤ (L'*A*K*N*B) * y*(deriv C.F z).re := by
    calc
      _ ≤ L'*(A*C.rayRadius y) := hJ.trans (mul_le_mul_of_nonneg_left hM hL.le)
      _ ≤ L'*(A*(K*(y*‖deriv C.F c‖))) := by gcongr
      _ ≤ L'*(A*(K*(y*(N*(B*(deriv C.F z).re))))) := by gcongr
      _ = _ := by ring
  have hmin := C.physical_clearance_of_derivative hz hmap
  rw [C.reflectedMap_gap]
  apply le_trans _ hmin
  dsimp only [k]
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have he : -z.im = w.im := by simp [z]
  rw [he]
  have HH' := mul_le_mul_of_nonneg_right hw (show 0 ≤ (L'*A*K*N*B)*(deriv C.F z).re by positivity [(C.deriv_re z hz)])
  nlinarith [mul_le_mul_of_nonneg_left hmax hη.le]

end CornerChart
end Muskat.Proof
