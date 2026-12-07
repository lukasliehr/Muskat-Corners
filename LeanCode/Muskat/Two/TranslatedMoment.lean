module

public import Muskat.Two.TimeMoments
public import Muskat.Two.MovingCenter

@[expose] public section

/-! The two partial derivatives of a horizontally translated height moment.
This is the chain rule used for the moving-frame trace law. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace Muskat.Two

def translatedMoment (F : ℝ → ℝ → ℝ) (η : ℝ → ℝ) (t x : ℝ) :=
  ∫ y, η (y-x)*F t y

def physicalTrace {I : Set ℝ} (S : TwoFluid I) (t x : ℝ) : ℝ :=
  correctedStream (equalStreamCoeff S) (S.f t) ⟨x,S.f t x⟩

theorem translatedMoment_integral_add (F : ℝ → ℝ → ℝ) (η : ℝ → ℝ) (t x : ℝ) :
    translatedMoment F η t x = ∫ y, η y*F t (x+y) := by
  rw [translatedMoment,← integral_add_left_eq_self (fun y => η (y-x)*F t y) x]
  simp only [add_sub_cancel_left]

theorem continuous_translatedMoment {F : ℝ → ℝ → ℝ} (hF : Continuous (Function.uncurry F))
    {η : ℝ → ℝ} (hη : IsTestOn univ η) : Continuous (Function.uncurry (translatedMoment F η)) := by
  let G (p : ℝ × ℝ) (y : ℝ) := η y*F p.1 (p.2+y)
  have hc : Continuous (Function.uncurry G) :=
    (hη.1.continuous.comp continuous_snd).mul (hF.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).add continuous_snd)))
  have hh := continuousOn_integral_of_compact_support (μ := volume) (f := G) (s := univ)
    hη.2.1.isCompact hc.continuousOn (fun p y _ hy => by simp only [G,image_eq_zero_of_notMem_tsupport hy,zero_mul])
  apply (continuousOn_univ.mp hh).congr
  intro p
  exact (translatedMoment_integral_add F η p.1 p.2).symm

theorem translated_test {η : ℝ → ℝ} (hη : IsTestOn univ η) (v : ℝ) :
    IsTestOn univ (fun y => η (y-v)) :=
  ⟨hη.1.comp (contDiff_id.sub contDiff_const),hη.2.1.comp_homeomorph (Homeomorph.addRight (-v)),subset_univ _⟩

theorem translatedMoment_space {F : ℝ → ℝ → ℝ} {t : ℝ} (hF : Continuous (F t))
    {η : ℝ → ℝ} (hη : IsTestOn univ η) (v : ℝ) :
    HasDerivAt (translatedMoment F η t) (-translatedMoment F (deriv η) t v) v := by
  let β (x : ℝ) := η (-x)
  have hc : HasCompactSupport β := hη.2.1.comp_homeomorph (Homeomorph.neg ℝ)
  have hβ : ContDiff ℝ 1 β := (hη.1.comp contDiff_neg).of_le (by decide)
  have he (v : ℝ) : translatedMoment F η t v = ((F t) ⋆[ContinuousLinearMap.mul ℝ ℝ] β) v := by
    simp only [translatedMoment,convolution_def,mul_apply',β,neg_sub]
    congr 1; funext y; ring
  have hd (x) : deriv β x = -deriv η (-x) := by
    have hh := ((hη.1.differentiable (by simp) (-x)).hasDerivAt.comp x (hasDerivAt_neg x))
    simpa [β,Function.comp_def] using hh.deriv
  rw [funext he]
  have h := hc.hasDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (hF.locallyIntegrable (μ := volume)) hβ v
  apply h.congr_deriv
  simp only [convolution_def,mul_apply',hd,neg_sub,translatedMoment,mul_neg,integral_neg]
  congr 2
  funext y; ring

/-- Differentiate a moment whose spatial test follows a differentiable
horizontal path. The graph itself has only the supplied time continuity. -/
theorem translatedGraphMoment_deriv {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b))
    (hμ : S.μLower = S.μUpper) {η : ℝ → ℝ} (hη : IsTestOn univ η) {t : ℝ}
    (ht : t ∈ Ioo a b) {α : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt α d t) :
    HasDerivAt (fun s => translatedMoment S.f η s (α s))
      (-translatedMoment (physicalTrace S) (deriv η) t (α t) -
        d*translatedMoment S.f (deriv η) t (α t)) t := by
  let proj := projIcc a b hab.le
  let f (s x : ℝ) := S.f (proj s) x
  let W (s x : ℝ) := physicalTrace S (proj s) x
  have hc : Continuous (Function.uncurry f) := (continuousHeight S).comp
    (((continuous_projIcc (h := hab.le)).comp continuous_fst).prodMk continuous_snd)
  have hT : Continuous (Function.uncurry W) := (continuous_correctedStream S _).comp
    (((continuous_projIcc (h := hab.le)).comp continuous_fst).prodMk
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk hc)))
  have hf (s) (hs : s ∈ Icc a b) : f s = S.f s := by simp [f,proj,projIcc_of_mem hab.le hs]
  have hw (s) (hs : s ∈ Icc a b) : W s = physicalTrace S s := by simp [W,proj,projIcc_of_mem hab.le hs]
  let H := translatedMoment f η
  let Y := translatedMoment W (deriv η)
  let X := translatedMoment f (deriv η)
  have htY := (continuous_translatedMoment hT (deriv_test hη)).neg
  have htX := (continuous_translatedMoment hc (deriv_test hη)).neg
  have htime (s) (hs : s ∈ Ioo a b) (v : ℝ) : HasDerivAt (fun s => H s v) (-Y s v) s := by
    have hηv := translated_test hη v
    have h := (graphMoment_hasDerivWithinAt hab S hμ hηv (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
    have h1 : Y s v = fluxMoment S (fun y => η (y-v)) s := by
      simp only [Y,translatedMoment,hw s (Ioo_subset_Icc_self hs),fluxMoment,physicalTrace,deriv_comp_sub_const]
      congr 1
      funext y; ring
    rw [h1]
    apply h.congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with s hst
    simp [H,translatedMoment,heightMoment,hf s hst]
  have hspace (s v : ℝ) : HasDerivAt (H s) (-X s v) v :=
    translatedMoment_space (hc.comp ((continuous_const (y := s)).prodMk continuous_id)) hη v
  let L₁ (s v : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (-Y s v)
  let L₂ (s v : ℝ) := ContinuousLinearMap.toSpanSingleton ℝ (-X s v)
  have h₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,α t), HasFDerivAt (H · p.2) (Function.uncurry L₁ p) p.1 := by
    filter_upwards [continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)] with p hp
    exact (htime _ hp _).hasFDerivAt
  have h₂ : ∀ᶠ p : ℝ × ℝ in 𝓝 (t,α t), HasFDerivAt (H p.1) (Function.uncurry L₂ p) p.2 :=
    .of_forall fun p => (hspace p.1 p.2).hasFDerivAt
  have hJ := hasStrictFDerivAt_uncurry_coprod (f := H) (f₁ := L₁) (f₂ := L₂) (u := (t,α t)) h₁ h₂
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp htY).continuousAt)
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := ℝ)).continuous.comp htX).continuousAt)
  have hh := hJ.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hd)
  have hval : -Y t (α t) - d*X t (α t) = -translatedMoment (physicalTrace S) (deriv η) t (α t) -
      d*translatedMoment S.f (deriv η) t (α t) := by
    simp only [Y,X,translatedMoment,hw t (Ioo_subset_Icc_self ht),hf t (Ioo_subset_Icc_self ht)]
  rw [← hval]
  apply (hh.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hst
    change (∫ y, η (y-α s)*S.f s y) = ∫ y, η (y-α s)* f s y
    rw [hf s hst]
  · change 1*(-Y t (α t))+d*(-X t (α t)) = _
    ring

end Muskat.Two
