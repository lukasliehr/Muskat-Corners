import Muskat.Two.GraphFlux

/-! The physical graph transport law, tested with a scalar time cutoff and
a compact smooth spatial moment. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

private def lowerSpaceTime {a b : ℝ} (S : TwoFluid (Icc a b)) : Set (ℝ × ℂ) :=
  {p | p.1 ∈ Icc a b ∧ p.2 ∈ below (S.f p.1)}

private theorem measurable_lowerSpaceTime {a b : ℝ} (hab : a ≤ b) (S : TwoFluid (Icc a b)) :
    MeasurableSet (lowerSpaceTime S) := by
  let G (p : ℝ × ℂ) := S.f (projIcc a b hab p.1) p.2.re
  have hc : Continuous G := (continuousHeight S).comp
    (((continuous_projIcc (h := hab)).comp continuous_fst).prodMk (Complex.continuous_re.comp continuous_snd))
  have he : lowerSpaceTime S = Prod.fst ⁻¹' Icc a b ∩ {p : ℝ × ℂ | p.2.im < G p} := by
    ext p
    change (p.1 ∈ Icc a b ∧ p.2.im < S.f p.1 p.2.re) ↔ (p.1 ∈ Icc a b ∧ p.2.im < G p)
    apply and_congr_right
    intro h
    simp only [G,projIcc_of_mem hab h]
  rw [he]
  exact (measurable_fst measurableSet_Icc).inter (isOpen_lt (Complex.continuous_im.comp continuous_snd) hc).measurableSet

private theorem lowerSpaceTime_integral {a b : ℝ} (hab : a ≤ b) (S : TwoFluid (Icc a b))
    (K : ℝ × ℂ → ℝ) (hK : Integrable K) :
    (∫ p in lowerSpaceTime S, K p) = ∫ t in Icc a b, ∫ z in below (S.f t), K (t,z) := by
  have hm := measurable_lowerSpaceTime hab S
  have hi : Integrable ((lowerSpaceTime S).indicator K) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact hK.indicator hm
  rw [← integral_indicator hm,Measure.volume_eq_prod,integral_prod _ hi,
    ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Icc a b
  · obtain ⟨L,hL⟩ := S.lipschitz
    rw [indicator_of_mem ht,← integral_indicator (isOpen_below (hL t ht).continuous).measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    by_cases hz : z ∈ below (S.f t)
    · exact (indicator_of_mem (show (t,z) ∈ lowerSpaceTime S from ⟨ht,hz⟩) K).trans (indicator_of_mem hz (fun z => K (t,z))).symm
    · exact (indicator_of_notMem (show (t,z) ∉ lowerSpaceTime S from fun h => hz h.2) K).trans
        (indicator_of_notMem hz (fun z => K (t,z))).symm
  · simp [Set.indicator,lowerSpaceTime,ht]

private theorem lower_height_integral {g : ℝ → ℝ} (hg : Continuous g) {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ x, |g x| ≤ H) {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    let β := verticalProfile H hH
    (∫ z in below g, tensorTest η β z) =
      (∫ x, η x*g x) + ((∫ y in Iio (-H), β y)+H)*(∫ x, η x) := by
  let β := (verticalProfile H hH : ℝ → ℝ)
  let c := (∫ y in Iio (-H), β y)+H
  have hβ := verticalProfile_test H hH
  have hi := hβ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hβ.2.1
  have hmass (x : ℝ) : ∫ y in Iio (g x), β y = g x + c := by
    have hh := abs_le.mp (hb x)
    have h := intervalIntegral.integral_Iio_sub_Iio hi.integrableOn hh.1
    have heq : ∫ y in Ico (-H) (g x), β y = ∫ _ in Ico (-H) (g x), (1:ℝ) := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro y hy
      exact verticalProfile_one hH (abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩)
    rw [heq,setIntegral_const,measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (sub_nonneg.mpr hh.1)] at h
    change (∫ y in Iio (g x), β y) - (∫ y in Iio (-H), β y) = (g x - -H) * 1 at h
    dsimp only [c]
    linarith
  let F (z : ℂ) := (below g).indicator (tensorTest η β) z
  have hm := (isOpen_below hg).measurableSet
  have hF := ((tensorTest_test hη hβ).1.continuous.integrable_of_hasCompactSupport
    (μ := volume) (tensorTest_compact hη.2.1 hβ.2.1)).indicator hm
  let F' (p : ℝ × ℝ) := F (Complex.measurableEquivRealProd.symm p)
  have he : (∫ z, F z) = ∫ p, F' p ∂volume.prod volume := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding F).symm
  have hF' : Integrable F' (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hF
  have hrow (x : ℝ) : ∫ y, F' (x,y) = η x*(g x+c) := by
    have he (y : ℝ) : F' (x,y) = η x * (Iio (g x)).indicator β y := by
      change (below g).indicator (tensorTest η β) ⟨x,y⟩ = _
      by_cases hy : y < g x <;> simp [below,tensorTest,Set.indicator,hy]
    simp only [he,integral_const_mul,integral_indicator measurableSet_Iio,hmass]
  change (∫ z in below g, tensorTest η β z) = (∫ x, η x*g x)+c*(∫ x, η x)
  rw [← integral_indicator hm]
  change (∫ z, F z) = _
  rw [he,integral_prod F' hF']
  simp_rw [hrow,mul_add]
  have hh : Integrable (fun x => η x*g x) :=
    (hη.1.continuous.mul hg).integrable_of_hasCompactSupport hη.2.1.mul_right
  rw [integral_add hh
    ((hη.1.continuous.integrable_of_hasCompactSupport hη.2.1).mul_const c),integral_mul_const,mul_comm _ c]

private def spaceTimeTest (τ : ℝ → ℝ) (ψ : ℂ → ℝ) (p : ℝ × ℂ) := τ p.1*ψ p.2

private theorem spaceTimeTest_isTest {I : Set ℝ} {τ : ℝ → ℝ} {ψ : ℂ → ℝ}
    (hτ : IsTestOn (interior I) τ) (hψ : IsTestOn univ ψ) :
    IsTestOn (interior I ×ˢ univ) (spaceTimeTest τ ψ) := by
  have hs : tsupport (spaceTimeTest τ ψ) ⊆ tsupport τ ×ˢ tsupport ψ := by
    apply closure_minimal _ ((isClosed_tsupport _).prod (isClosed_tsupport _))
    intro p hp
    change τ p.1*ψ p.2 ≠ 0 at hp
    exact ⟨subset_tsupport _ (left_ne_zero_of_mul hp),subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  exact ⟨(hτ.1.comp contDiff_fst).mul (hψ.1.comp contDiff_snd),
    (hτ.2.1.isCompact.prod hψ.2.1.isCompact).of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans (Set.prod_mono hτ.2.2 (subset_univ _))⟩

private theorem spaceTimeTest_deriv {τ : ℝ → ℝ} {ψ : ℂ → ℝ} (hτ : ContDiff ℝ ∞ τ)
    (hψ : ContDiff ℝ ∞ ψ) (p : ℝ × ℂ) (s : ℝ) (v : ℂ) :
    fderiv ℝ (spaceTimeTest τ ψ) p (s,v) =
      deriv τ p.1 * s * ψ p.2 + τ p.1 * fderiv ℝ ψ p.2 v := by
  have ht := ((hτ.differentiable (by simp) p.1).hasDerivAt.hasFDerivAt.comp p
    (ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt)
  have hx := ((hψ.differentiable (by simp) p.2).hasFDerivAt.comp p
    (ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt)
  change fderiv ℝ ((τ ∘ Prod.fst)*(ψ ∘ Prod.snd)) p (s,v) = _
  rw [(ht.mul hx).fderiv]
  simp
  ring

/-- Height moment of a spatial test. -/
def heightMoment (f : ℝ → ℝ → ℝ) (η : ℝ → ℝ) (t : ℝ) := ∫ x, η x*f t x

/-- Flux moment for any physical stream representative. -/
def streamFluxMoment (f : ℝ → ℝ → ℝ) (w : ℝ → ℂ → ℝ) (η : ℝ → ℝ) (t : ℝ) :=
  ∫ x, w t ⟨x,f t x⟩ * deriv η x

/-- Pair the spatial derivative of the test with the physical stream trace. -/
def fluxMoment {I : Set ℝ} (S : TwoFluid I) (η : ℝ → ℝ) (t : ℝ) :=
  ∫ x, correctedStream (equalStreamCoeff S) (S.f t) ⟨x,S.f t x⟩ * deriv η x

theorem continuous_integral_test {a b : ℝ} {F : Icc a b → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F)) {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    Continuous (fun t => ∫ x, η x * F t x) := by
  obtain ⟨C,hC⟩ := (isCompact_univ.prod hη.2.1.isCompact).exists_bound_of_continuousOn hF.continuousOn
  have hi := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  apply continuous_iff_continuousAt.mpr
  intro t
  apply continuousAt_of_dominated (bound := fun x => ‖η x‖*C)
    (.of_forall fun s => (hη.1.continuous.mul (hF.comp ((continuous_const (y := s)).prodMk continuous_id))).aestronglyMeasurable)
    _ (hi.norm.mul_const C)
  · apply Eventually.of_forall
    intro x
    exact (continuous_const.mul (hF.comp (continuous_id.prodMk continuous_const))).continuousAt
  · apply Eventually.of_forall
    intro s
    apply Eventually.of_forall
    intro x
    by_cases hx : η x = 0
    · simp [hx]
    · change ‖η x*F s x‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (s,x) ⟨mem_univ _,subset_tsupport _ hx⟩) (norm_nonneg _)

theorem heightMoment_continuous {a b : ℝ} (S : TwoFluid (Icc a b)) {η : ℝ → ℝ}
    (hη : IsTestOn univ η) : ContinuousOn (heightMoment S.f η) (Icc a b) :=
  continuousOn_iff_continuous_restrict.mpr (continuous_integral_test (continuousHeight S) hη)

theorem fluxMoment_continuous {a b : ℝ} (S : TwoFluid (Icc a b)) {η : ℝ → ℝ}
    (hη : IsTestOn univ η) : ContinuousOn (fluxMoment S η) (Icc a b) := by
  let G (t : Icc a b) (x : ℝ) := correctedStream (equalStreamCoeff S) (S.f t) ⟨x,S.f t x⟩
  have hc : Continuous (Function.uncurry G) := (continuous_correctedStream S _).comp
    (continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_snd.prodMk (continuousHeight S))))
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun t : Icc a b => ∫ x, G t x*deriv η x)
  simpa only [mul_comm _ (deriv η _)] using
    (continuous_integral_test hc (deriv_test hη))

private theorem integral_time_deriv_zero {a b : ℝ} {τ : ℝ → ℝ} (hτ : IsTestOn (interior (Icc a b)) τ) :
    (∫ t in Icc a b, deriv τ t) = 0 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun t ht =>
    image_eq_zero_of_notMem_tsupport (fun h => ht (interior_subset (hτ.2.2 (tsupport_deriv_subset h)))))]
  have hd := deriv_test (Proof.testOn_mono hτ (subset_univ _))
  have hi := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
  obtain ⟨R,hR,hb⟩ := hτ.2.1.isBounded.exists_pos_norm_lt
  have hzero (x : ℝ) (hx : R ≤ |x|) : τ x = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h => hx.not_gt (hb _ h))
  have hlow : Tendsto τ atBot (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_le_atBot (-R)] with x hx
    exact (hzero x (by linarith [neg_le_abs x])).symm)
  have hhigh : Tendsto τ atTop (𝓝 0) := tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop R] with x hx
    exact (hzero x (hx.trans (le_abs_self x))).symm)
  simpa using integral_of_hasDerivAt_of_tendsto (fun x => (hτ.1.differentiable (by simp) x).hasDerivAt)
    hi hlow hhigh

/-- The spatial height moment has weak time derivative equal to minus its
flux moment. This is obtained from the supplied three-dimensional transport
law using a vertical cutoff equal to one throughout the range of the graphs. -/
theorem weakGraphMoment_of_stream {a b : ℝ} (hab : a ≤ b) (S : TwoFluid (Icc a b)) 
    {w : ℝ → ℂ → ℝ} (hw : ∀ t ∈ Icc a b, Continuous (w t)) (hs : ∀ t ∈ Icc a b, IsPhysicalStream (S.u t) (w t))
    {η τ : ℝ → ℝ} (hη : IsTestOn univ η) (hτ : IsTestOn (interior (Icc a b)) τ) :
    (∫ t in Icc a b, deriv τ t * heightMoment S.f η t) =
      ∫ t in Icc a b, τ t * streamFluxMoment S.f w η t := by
  obtain ⟨H,hH⟩ := S.bounded
  have hH₀ := (abs_nonneg _).trans (hH a (left_mem_Icc.mpr hab) 0)
  let β := (verticalProfile H hH₀ : ℝ → ℝ)
  let ψ := tensorTest η β
  let Φ := spaceTimeTest τ ψ
  let D := lowerSpaceTime S
  let I := Icc a b
  let k := ((∫ y in Iio (-H), β y)+H)*(∫ x, η x)
  obtain ⟨L,hL⟩ := S.lipschitz
  have hβ := verticalProfile_test H hH₀
  have hψ : IsTestOn univ ψ := tensorTest_test hη hβ
  have hΦ := spaceTimeTest_isTest hτ hψ
  obtain ⟨hft,hadv,he⟩ := transportComponents S hΦ
  let F (p : ℝ × ℂ) := fderiv ℝ Φ p (1,0)
  let A (p : ℝ × ℂ) := fderiv ℝ Φ p (0,S.u p.1 p.2)
  change (∫ p in D, F p) = -(∫ p in D, A p) at he
  rw [lowerSpaceTime_integral hab S F hft,lowerSpaceTime_integral hab S A hadv] at he
  have hf (t : ℝ) (ht : t ∈ I) : (∫ z in below (S.f t), F (t,z)) =
      deriv τ t * (heightMoment S.f η t + k) := by
    have hh (z : ℂ) : F (t,z) = deriv τ t * ψ z := by
      simp only [F,Φ,spaceTimeTest_deriv hτ.1 hψ.1,mul_one,map_zero,mul_zero,add_zero]
    simp only [hh,integral_const_mul]
    exact congrArg _ (lower_height_integral (hL t ht).continuous hH₀ (hH t ht) hη)
  have ha (t : ℝ) (ht : t ∈ I) : (∫ z in below (S.f t), A (t,z)) = -(τ t * streamFluxMoment S.f w η t) := by
    let u := S.u t
    have hh (z : ℂ) : A (t,z) = τ t * (u z).re * tensorTest (deriv η) β z +
        τ t*(u z).im * tensorTest η (deriv β) z := by
      have hv : (u z).re • (1:ℂ) + (u z).im • Complex.I = u z := by simp [Complex.real_smul]
      have hχ : spatialD 1 ψ z = deriv η z.re*β z.im ∧ spatialD Complex.I ψ z = η z.re*deriv β z.im :=
        tensorTest_partials hη.1 hβ.1 z
      simp only [A,Φ,spaceTimeTest_deriv hτ.1 hψ.1,mul_zero,zero_mul,zero_add]
      change τ t*fderiv ℝ ψ z (u z) = _
      rw [show fderiv ℝ ψ z (u z) = (u z).re*spatialD 1 ψ z + (u z).im*spatialD Complex.I ψ z by
        calc
          _ = fderiv ℝ ψ z ((u z).re • 1 + (u z).im • Complex.I) := congrArg _ hv.symm
          _ = _ := by simp only [map_add,map_smul,smul_eq_mul,spatialD]]
      rw [hχ.1,hχ.2]
      simp only [tensorTest]
      ring
    have hi₁ : IntegrableOn (fun z => (u z).re * tensorTest (deriv η) β z) (below (S.f t)) :=
      (component_test_integrable S ht Complex.reCLM (tensorTest_test (deriv_test hη) hβ)).integrableOn
    have hi₂ : IntegrableOn (fun z => (u z).im * tensorTest η (deriv β) z) (below (S.f t)) :=
      (component_test_integrable S ht Complex.imCLM (tensorTest_test hη (deriv_test hβ))).integrableOn
    have hflux := graphFlux_of_stream S ht (hw t ht) (hs t ht) hH₀ (hH t ht) hη
    change (∫ z in below (S.f t), (u z).re * tensorTest (deriv η) β z) +
      (∫ z in below (S.f t), (u z).im * tensorTest η (deriv β) z) = -streamFluxMoment S.f w η t at hflux
    simp only [hh,mul_assoc,← mul_add,integral_const_mul,integral_add hi₁ hi₂,hflux,mul_neg]
  rw [setIntegral_congr_fun measurableSet_Icc hf,setIntegral_congr_fun measurableSet_Icc ha,integral_neg,neg_neg] at he
  have htD := deriv_test (Proof.testOn_mono hτ (subset_univ _))
  have hprod : IntegrableOn (fun t => deriv τ t * heightMoment S.f η t) I :=
    (htD.1.continuous.continuousOn.mul (heightMoment_continuous S hη)).integrableOn_compact isCompact_Icc
  have hconst : IntegrableOn (deriv τ) I :=  (htD.1.continuous.integrable_of_hasCompactSupport (μ := volume) htD.2.1).integrableOn (s := I)
  dsimp only [I] at hprod hconst
  simp only [mul_add,integral_add hprod (hconst.mul_const k),integral_mul_const,integral_time_deriv_zero hτ,
    zero_mul,add_zero] at he
  exact he

theorem weakGraphMoment {a b : ℝ} (hab : a ≤ b) (S : TwoFluid (Icc a b)) (hμ : S.μLower = S.μUpper)
    {η τ : ℝ → ℝ} (hη : IsTestOn univ η) (hτ : IsTestOn (interior (Icc a b)) τ) :
    (∫ t in Icc a b, deriv τ t * heightMoment S.f η t) =
      ∫ t in Icc a b, τ t * fluxMoment S η t :=
  weakGraphMoment_of_stream (w := fun t => correctedStream (equalStreamCoeff S) (S.f t)) hab S (fun t ht => (continuous_correctedStream S _).comp
    ((continuous_const (y := (⟨t,ht⟩ : Icc a b))).prodMk continuous_id)) (fun _ ht _ h => equalSelection S ht hμ h) hη hτ

end Muskat.Two
