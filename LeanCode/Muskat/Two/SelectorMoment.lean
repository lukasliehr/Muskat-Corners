module

public import Muskat.Two.SelectorTests
public import Muskat.Two.UnequalTrace

@[expose] public section

/-! Localized height and auxiliary-stream moments for the unequal-viscosity graph law. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def selectorPair (η g : ℝ → ℝ) (x r : ℝ) := ∫ y, η y*g (x+r*y)

def selectorHeight (η g : ℝ → ℝ) (x r : ℝ) := r*selectorPair η g x r

def auxiliaryTrace {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t x : ℝ) :=
  physicalStreamAt S hμ t ⟨x,S.f t x⟩ + hydraulicSlope S*x

theorem auxiliaryTrace_at {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper)
    {t : ℝ} (ht : t ∈ I) (x : ℝ) :
    auxiliaryTrace S hμ t x = (hydraulicCoordinate S hμ ⟨t,ht⟩ ⟨x,S.f t x⟩).re := by
  rw [auxiliaryTrace,physicalStreamAt_mem S hμ ht]
  change ((hydraulicState S hμ ⟨t,ht⟩).stream ⟨x,S.f t x⟩ - hydraulicSlope S*x)+_ = _
  rw [sub_add_cancel]; rfl

theorem selectorPair_error {η F G : ℝ → ℝ} (hη : IsTestOn univ η) (hF : Continuous F)
    (hG : Continuous G) {E : ℝ} (he : ∀ x ∈ tsupport η, |F x-G x| ≤ E) :
    |(∫ x, η x*F x) - ∫ x, η x*G x| ≤ E*(∫ x, |η x|) := by
  have int (H : ℝ → ℝ) (h : Continuous H) : Integrable (fun x => η x*H x) :=
    (hη.1.continuous.mul h).integrable_of_hasCompactSupport hη.2.1.mul_right
  have iη := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  rw [←integral_sub (int F hF) (int G hG),←integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  apply integral_mono ((int F hF).sub (int G hG)).abs (iη.abs.const_mul E)
  intro x
  change |η x*F x-η x*G x| ≤ E*|η x|
  rw [←mul_sub,abs_mul,mul_comm E]
  by_cases hn : η x = 0
  · simp [hn]
  · exact mul_le_mul_of_nonneg_left (he x (subset_tsupport _ hn)) (abs_nonneg _)

theorem selectorPair_continuous {T : Type*} [TopologicalSpace T] {g : T → ℝ → ℝ}
    (hc : Continuous (uncurry g)) {η : ℝ → ℝ} (hη : IsTestOn univ η) (r : ℝ) :
    Continuous (fun p : T × ℝ => selectorPair η (g p.1) p.2 r) := by
  let F (p : T × ℝ) (y : ℝ) := η y*g p.1 (p.2+r*y)
  have hc' : Continuous (uncurry F) := (hη.1.continuous.comp continuous_snd).mul
    (hc.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_snd.comp continuous_fst).add
      (continuous_const.mul continuous_snd))))
  have H := continuousOn_integral_of_compact_support (μ := volume) (f := F) (s := univ)
    hη.2.1.isCompact hc'.continuousOn (fun p y _ hy => by simp [F,image_eq_zero_of_notMem_tsupport hy])
  exact continuousOn_univ.mp H

theorem selector_scaled_flux {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper)
    {φ : ℝ → ℝ} (hφ : IsTestOn univ φ) {r : ℝ} (hr : 0 < r) (x : ℝ) {t : ℝ} (ht : t ∈ I) :
    let η := selectorTest φ
    streamFluxMoment S.f (physicalStreamAt S hμ) (fun v => η ((v-x)/r)) t =
      selectorPair (deriv η) (auxiliaryTrace S hμ t) x r := by
  intro η
  have hη := selectorTest_isTest hφ
  let W (y : ℝ) := physicalStreamAt S hμ t ⟨y,S.f t y⟩
  have hg := S.lipschitz.choose_spec t ht
  have hW : Continuous W := by
    unfold W; rw [physicalStreamAt_mem S hμ ht]
    exact (HydraulicState.physical_continuous _).comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk hg.continuous))
  have hd (v : ℝ) : deriv (fun v => η ((v-x)/r)) v = deriv η ((v-x)/r)/r := by
    have H := (hη.1.differentiable (by simp) _).hasDerivAt.comp v (((hasDerivAt_id v).sub_const x).div_const r)
    simpa [Function.comp_def,div_eq_mul_inv] using H.deriv
  unfold streamFluxMoment
  simp_rw [hd]
  change (∫ v, W v*(deriv η ((v-x)/r)/r)) = _
  simp_rw [show ∀ v, W v*(deriv η ((v-x)/r)/r) = (deriv η ((v-x)/r)*W v)/r from fun v => by ring,
    integral_div,shiftScale_integral _ _ _ hr,mul_div_cancel_left₀ _ hr.ne']
  let c := hydraulicSlope S
  have HD := deriv_test hη
  have H₁ : Integrable (fun u => deriv η u*W (x+r*u)) := (HD.1.continuous.mul
    (hW.comp (continuous_const.add (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport HD.2.1.mul_right
  have H₂ : Integrable (fun u : ℝ => deriv η u*((c*x)+(c*r)*u)) :=
    (HD.1.continuous.mul (continuous_const.add (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport HD.2.1.mul_right
  have hzero : (∫ u : ℝ, deriv η u*((c*x)+(c*r)*u))=0 := selectorTest_affine (deriv_test hφ) _ _
  have HE (u : ℝ) : deriv η u * auxiliaryTrace S hμ t (x+r*u) =
      deriv η u*W (x+r*u)+deriv η u*((c*x)+(c*r)*u) := by dsimp [auxiliaryTrace,W,c]; ring
  simp only [selectorPair,HE,integral_add H₁ H₂,hzero,add_zero]

/-- Fixed physical test center, with either time endpoint allowed. -/
theorem selector_transport {a b c d P : ℝ} (hab : a ≤ b) (hcd : c < d)
    (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper) (hJ : Icc c d ⊆ Icc a b)
    (hP : ∀ t (ht : t ∈ Icc c d), (⟨t,hJ ht⟩ : Icc a b) ∈ dissipationLevel S P)
    {φ : ℝ → ℝ} (hφ : IsTestOn univ φ) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    let η := selectorTest φ
    ContinuousOn (fun t => selectorPair (deriv η) (auxiliaryTrace S hμ t) x r) (Icc c d) ∧
    ∀ {s t : ℝ}, s ∈ Icc c d → t ∈ Icc c d →
      selectorHeight η (S.f t) x r - selectorHeight η (S.f s) x r =
        -(∫ v in s..t, selectorPair (deriv η) (auxiliaryTrace S hμ v) x r) := by
  intro η
  let T (u : ℝ) := η ((u-x)/r)
  have hT : IsTestOn univ T := translated_test (scale_test (selectorTest_isTest hφ) hr) x
  have HE (t : ℝ) (ht : t ∈ Icc c d) : streamFluxMoment S.f (physicalStreamAt S hμ) T t =
      selectorPair (deriv η) (auxiliaryTrace S hμ t) x r := selector_scaled_flux S hμ hφ hr x (hJ ht)
  refine ⟨(physicalFlux_continuousOn S hμ hJ hP hT).congr (fun t ht => (HE t ht).symm),?_⟩
  intro s t hs ht
  have H := unequalTraceTransport hab hcd S hμ hJ hP hT hs ht
  have hF (u : ℝ) : heightMoment S.f T u = selectorHeight η (S.f u) x r :=
    shiftScale_integral η (S.f u) x hr
  rw [hF,hF] at H
  exact H.trans (congrArg Neg.neg (intervalIntegral.integral_congr (fun u hu => HE u ((uIcc_subset_Icc hs ht) hu))))

end Muskat.Two
