module

public import Muskat.Analysis.RectangleSlices
public import Muskat.One.BottomFlux

@[expose] public section

/-! Integrated thin-sector Poincaré inequality in the actual normalized exterior chart. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof

theorem upperRect_integrable_slices {R t : ℝ} {f : ℂ → ℝ} (hi : IntegrableOn f (upperRect R t)) :
    IntegrableOn (fun x : ℝ => ∫ s in Icc t R, f ⟨x,s⟩) (Icc (-R) R) ∧
      ∀ᵐ x ∂volume.restrict (Icc (-R) R), IntegrableOn (fun s : ℝ => f ⟨x,s⟩) (Icc t R) := by
  let Q := Complex.measurableEquivRealProd.symm
  let A := Icc (-R) R ×ˢ Icc t R
  have he : Q '' A = upperRect R t := by
    ext z; constructor
    · rintro ⟨⟨x,s⟩,⟨hx,hs⟩,rfl⟩; exact ⟨hx.1,hx.2,hs.1,hs.2⟩
    · intro hz; exact ⟨(z.re,z.im),⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩,rfl⟩
  have hm := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← he] at hi
  have hk := (hm.integrableOn_image Q.measurableEmbedding).mp hi
  change Integrable (fun z : ℝ × ℝ => f ⟨z.1,z.2⟩) (volume.restrict (Icc (-R) R ×ˢ Icc t R)) at hk
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hk
  exact ⟨hk.integral_prod_left,hk.prod_right_ae⟩

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem local_pinned_lipschitz {e s δ : ℝ} (he : e ∈ Ioo (0:ℝ) (1/64))
    (hδ : δ ≤ 1) {b : RealField} (V : DiskObstacle e s b) (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) {p : ℂ} (hp : ‖p‖ < 1/64) :
    ∃ K : ℝ≥0, ∃ U ∈ 𝓝 p, LipschitzOnWith K V.value U := by
  by_cases hp₀ : p = 0
  · refine ⟨0,ball 0 e,by rw [hp₀]; exact ball_mem_nhds 0 he.1,LipschitzOnWith.of_dist_le_mul ?_⟩
    have hz (x : ℂ) (hx : x ∈ ball 0 e) : V.value x = 0 := by
      have hh := mem_ball_zero_iff.mp hx
      rw [V.boundary _ (fun h => hh.not_ge h.1.le),capLift_inner s (by linarith [he.2])]
    intro x hx y hy; simp [hz x hx,hz y hy]
  have hpn := norm_pos_iff.mpr hp₀
  let M := 1280*‖p‖
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨⟨M,hM⟩,ball p (‖p‖/2),ball_mem_nhds _ (half_pos hpn),LipschitzOnWith.of_dist_le_mul ?_⟩
  have hl := pin_local_lipschitz he.1 (by norm_num : (0:ℝ)<1/16) (by norm_num) (by linarith [he.2])
    zero_lt_one le_rfl V hb (fun z hz hρ => (H z hz hρ).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖z‖)])) hpn (by linarith)
  intro x hx y hy
  change |V.value x-V.value y| ≤ (1280*‖p‖)*dist x y
  simpa only [mul_one] using hl x hx y hy

theorem pinned_lipschitz_reflected_rectangle {y a t e s δ : ℝ} (hy : 0 < y)
    (ht : 0 < t) (he : e ∈ Ioo (0:ℝ) (1/64)) (hδ : δ ≤ 1) {L : ℝ≥0} (hg : LipschitzWith L g)
    {b : RealField} (V : DiskObstacle e s b) (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2)
    (hsmall : ∀ w ∈ upperRect (4*a) t, ‖(C.scaledChart hy).reflectedMap w‖ < 1/64) :
    ∃ K : ℝ≥0, LipschitzOnWith K (V.value ∘ (C.scaledChart hy).reflectedMap) (upperRect (4*a) t) := by
  let D := C.scaledChart hy
  let G := rescaleGraph g (C.F 0) (C.rayRadius y)
  have hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy)
  have hΞ : Continuous D.reflectedMap := D.reflectedMap_continuous hG.continuous
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (upperRect_compact _ _)
  intro w hw
  have hwi := ht.trans_le hw.2.2.1
  have hc : ContDiffAt ℝ 1 (fun z : ℂ => D.F (conj z)) w := ((D.analytic _ (neg_lt_zero.mpr hwi)).restrictScalars
    (𝕜 := ℝ)).contDiffAt.comp w Complex.conjCLE.contDiff.contDiffAt
  obtain ⟨K,U,hU,hK⟩ := hc.exists_lipschitzOnWith
  have hJ := (graphReflection_lipschitz hG).comp_lipschitzOnWith hK
  obtain ⟨M,B,hB,hM⟩ := local_pinned_lipschitz he hδ V hb H (hsmall w hw)
  have him := hΞ.continuousAt.preimage_mem_nhds hB
  refine ⟨M*((2+2*L)*K),U ∩ (D.reflectedMap ⁻¹' B),mem_nhdsWithin_of_mem_nhds (inter_mem hU him),?_⟩
  exact hM.comp (hJ.mono inter_subset_left) inter_subset_right

/-- The factor b² comes from the thickness of the positive exterior collar. The
constant 4(2+2L)² is the distortion of the physical graph reflection. -/
theorem exterior_vertical_poincare {y a t e s δ β : ℝ} (hy : 0 < y) (ha : 0 < a)
    (ht : t ∈ Ioc 0 (4*a)) (he : e ∈ Ioo (0:ℝ) (1/64)) (hδ : δ ≤ 1)
    (hβ : β ∈ Icc (0:ℝ) 1) {L : ℝ≥0} (hg : LipschitzWith L g)
    {b : RealField} (V : DiskObstacle e s b) (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) :
    let D := C.scaledChart hy
    let Ξ := D.reflectedMap
    let G := rescaleGraph g (C.F 0) (C.rayRadius y)
    let A := upperRect (4*a) t
    (∀ w ∈ A, ‖Ξ w‖ < 1/64) →
    (∀ w ∈ A, β*|w.re| ≤ w.im → V.value (Ξ w) = 0) →
    (∀ w ∈ A, 0 < V.value (Ξ w) → DifferentiableAt ℝ G (D.F (conj w)).re) →
    let S (w : ℂ) := (traceCutoff a ha w.re)^2 * V.value (Ξ w)^2 / w.re^4
    let E (w : ℂ) := (exteriorWeight ha w)^2*(‖deriv (C.scaledMap y) (conj w)‖^2*gradientPair V.value V.value (Ξ w))
    IntegrableOn S A → IntegrableOn E A →
    (∫ w in A, S w) ≤ β^2*(4*(2+2*(L:ℝ))^2)*(∫ w in A, E w) := by
  intro D Ξ G A hsmall hcone hdiff S E hS hE
  let R := 4*a
  let v := V.value ∘ Ξ
  let C₀ := 4*(2+2*(L:ℝ))^2
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy)
  obtain ⟨K,hlip⟩ := C.pinned_lipschitz_reflected_rectangle hy ht.1 he hδ hg V hb H hsmall
  have hi := upperRect_integrable_slices hS
  have hj := upperRect_integrable_slices hE
  rw [integral_upperRect hS,integral_upperRect hE,←integral_const_mul]
  apply setIntegral_mono_ae_restrict hi.1 (hj.1.const_mul _)
  filter_upwards [hj.2,self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hEx hx
  let z (u : ℝ) : ℂ := ⟨x,u⟩
  let F (u : ℝ) := v (z u)
  have hxz (u : ℝ) (hu : u ∈ Icc t R) : z u ∈ A := ⟨hx.1,hx.2,hu.1,hu.2⟩
  have heq (u : ℝ) : (x:ℂ)+(u:ℂ)*Complex.I = z u := by apply Complex.ext <;> simp [z]
  have hz (u : ℝ) : HasDerivAt z Complex.I u := by
    rw [←funext heq]
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := u)).mul_const Complex.I).const_add (x:ℂ)
  have hlz : LipschitzWith 1 z := by
    apply LipschitzWith.of_dist_le_mul
    intro u v
    rw [←heq,←heq,dist_add_left,dist_eq_norm,←sub_mul,norm_mul,Complex.norm_I,mul_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,Real.dist_eq]
    simp
  have hL : LipschitzOnWith (K*1) F (Icc t R) := hlip.comp hlz.lipschitzOnWith hxz
  have hD : IntegrableOn (fun s => deriv F s^2) (Icc t R) := by
    rw [IntegrableOn,← Measure.restrict_congr_set (Ioo_ae_eq_Icc (a := t) (b := R))]
    apply (integrableOn_const (isBounded_Ioo (a := t) (b := R)).measure_lt_top.ne (C := ((K*1:ℝ≥0):ℝ)^2)).mono'
      ((measurable_deriv F).pow_const 2).aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with u hu
    have hh := norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_Ioo.mem_nhds hu) Ioo_subset_Icc_self) hL
    simpa only [Real.norm_eq_abs,abs_sq,sq_abs] using (sq_le_sq₀ (norm_nonneg _) (K*1).coe_nonneg).mpr hh
  have HP := thin_slice_poincare (x := x) ht.1.le ht.2 hβ.1 hβ.2 (abs_le.mpr ⟨hx.1,hx.2⟩) hL
    (fun s hs htop => hcone _ (hxz s hs) htop) hD
  let Q := (traceCutoff a ha x/x)^2
  let W := (traceCutoff a ha x)^2/x^4
  have hW : 0 ≤ W := div_nonneg (sq_nonneg _) (by positivity)
  have hQ : 0 ≤ Q := sq_nonneg _
  have hPartial (u : ℝ) (hu : u ∈ Icc t R) : Q*deriv F u^2 ≤ C₀*E (z u) := by
    let w := z u
    have hi := ht.1.trans_le hu.1
    have hreg := hdiff w (hxz u hu)
    have hbase : deriv F u^2 ≤ C₀*(‖deriv (C.scaledMap y) (conj w)‖^2 * gradientPair V.value V.value (Ξ w)) := by
      rcases (V.bounds (Ξ w)).1.eq_or_lt with hzero | hp
      · have hm : IsLocalMin F u := Eventually.of_forall (fun s => (show F u=0 from hzero.symm) ▸ (V.bounds _).1)
        rw [hm.deriv_eq_zero,zero_pow (by decide : 2≠0)]
        exact mul_nonneg hC₀ (mul_nonneg (sq_nonneg _) (gradientPair_nonneg ..))
      have hpin : e < ‖Ξ w‖ := by
        by_contra! h
        have h₀ := V.boundary _ (fun h' => h.not_gt h'.1)
        rw [capLift_inner s (by linarith [he.2])] at h₀
        exact hp.ne' h₀
      have hm : Ξ w ∈ pinDomain e := ⟨hpin,by linarith [hsmall w (hxz u hu)]⟩
      have hv : DifferentiableAt ℝ V.value (Ξ w) :=
        (V.regular.differentiableOn (by decide) _ hm).differentiableAt ((pinDomain e).isOpen.mem_nhds hm)
      have hdΞ := (D.reflected_hasFDerivAt (w := w) hi (hreg hp)).differentiableAt
      have hd' : HasDerivAt F (fderiv ℝ v w Complex.I) u := (hv.comp w hdΞ).hasFDerivAt.comp_hasDerivAt u (hz u)
      have HG := D.exterior_gradient_control (w := w) hi hG (hreg hp) hv
      have hF : (D.F : ℂ → ℂ) = C.scaledMap y := funext (C.scaledChart_apply hy)
      rw [hF] at HG
      rw [hd'.deriv]
      apply le_trans _ HG
      change (fderiv ℝ v w Complex.I)^2 ≤ (fderiv ℝ v w 1)*(fderiv ℝ v w 1)+(fderiv ℝ v w Complex.I)*(fderiv ℝ v w Complex.I)
      nlinarith [sq_nonneg (fderiv ℝ v w 1)]
    change Q*_ ≤ C₀*(Q*(‖deriv (C.scaledMap y) (conj w)‖^2 * gradientPair V.value V.value (Ξ w)))
    calc
      _ ≤ Q*(C₀*_) := mul_le_mul_of_nonneg_left hbase hQ
      _ = _ := by ring
  have Hder := setIntegral_mono_ae_restrict (hD.const_mul Q) (hEx.const_mul C₀)
    (by filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with u hu; exact hPartial u hu)
  change (∫ u in Icc t R, Q*deriv F u^2) ≤ ∫ u in Icc t R, C₀*E (z u) at Hder
  rw [integral_const_mul,integral_const_mul] at Hder
  have hWQ : W*(β*|x|)^2 = β^2*Q := by
    by_cases h : x=0
    · simp [W,Q,h]
    · dsimp [W,Q]; rw [mul_pow,sq_abs]; field_simp
  have hform (u : ℝ) : S (z u) = W*F u^2 := by dsimp [S,W,F,z,v]; ring
  change (∫ u in Icc t R, S (z u)) ≤ (β^2*C₀)*∫ u in Icc t R, E (z u)
  simp_rw [hform,integral_const_mul]
  calc
    _ ≤ W*((β*|x|)^2*∫ u in Icc t R, deriv F u^2) := mul_le_mul_of_nonneg_left HP hW
    _ = β^2*(Q*∫ u in Icc t R, deriv F u^2) := by rw [←mul_assoc,hWQ,mul_assoc]
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left Hder (sq_nonneg _)

end CornerChart
end Muskat.Proof
