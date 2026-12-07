module

public import Muskat.Two.TranslatedMoment

@[expose] public section

/-! The exact flux law in the moving frame. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

def scaledHeight (f : ℝ → ℝ → ℝ) (γ : ℝ → ℂ) (r t x : ℝ) :=
  (f t ((γ t).re+r*x)-(γ t).im)/r

def nonlinearTrace (c : ℝ) (g : ℝ → ℝ) (x : ℝ) := renormalizedStream c g ⟨x,g x⟩

theorem scale_test {η : ℝ → ℝ} (hη : IsTestOn univ η) {r : ℝ} (hr : 0 < r) :
    IsTestOn univ (fun x => η (x/r)) := by
  refine ⟨hη.1.comp (contDiff_id.div_const r),?_,subset_univ _⟩
  have hh := hη.2.1.comp_homeomorph (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  convert hh using 1
  funext x
  change η (x/r) = η (r⁻¹*x)
  rw [div_eq_mul_inv,mul_comm]

theorem scale_test_deriv {η : ℝ → ℝ} (hη : IsTestOn univ η) (r x : ℝ) :
    deriv (fun v => η (v/r)) x = deriv η (x/r)/r := by
  simpa [Function.comp_def,div_eq_mul_inv] using
    ((hη.1.differentiable (by simp) _).hasDerivAt.comp x ((hasDerivAt_id x).div_const r)).deriv

theorem shiftScale_integral (η F : ℝ → ℝ) (v : ℝ) {r : ℝ} (hr : 0 < r) :
    (∫ y : ℝ, η ((y-v)/r)*F y) = r*(∫ x, η x*F (v+r*x)) := by
  let k := fun y : ℝ => η ((y-v)/r)*F y
  have h := volume.integral_comp_smul_of_nonneg (fun x => k (v+x)) r (hR := hr.le)
  simp only [Module.finrank_self,pow_one,smul_eq_mul,integral_add_left_eq_self k v] at h
  have he (x : ℝ) : k (v+r*x) = η x*F (v+r*x) := by
    simp [k,hr.ne']
  simp_rw [he] at h
  change (∫ y, k y) = _
  rw [h,← mul_assoc,mul_inv_cancel₀ hr.ne',one_mul]

theorem integral_test_affine {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    (∫ x, deriv η x) = 0 ∧ (∫ x : ℝ, deriv η x*x) = -(∫ x, η x) := by
  have hi := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  have hd := deriv_test hη
  have hi' := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
  have h₁ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := fun _ : ℝ => (1:ℝ))
    (g := η) (v := 1) (μ := volume) (by simp) (by simpa only [one_mul,fderiv_apply_one_eq_deriv] using hi')
    (by simpa using hi) (fun _ _ => differentiableAt_const _) (fun x _ => hη.1.differentiable (by simp) x)
  have h₂ := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := id) (g := η) (v := (1:ℝ))
    (μ := volume) (by simpa using hi)
    (by
      change Integrable (fun x : ℝ => x*deriv η x)
      exact (continuous_id.mul hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left)
    ((continuous_id.mul hη.1.continuous).integrable_of_hasCompactSupport hη.2.1.mul_left)
    (fun _ _ => differentiableAt_id) (fun x _ => hη.1.differentiable (by simp) x)
  exact ⟨by simpa only [one_mul,fderiv_apply_one_eq_deriv,deriv_const,zero_mul,integral_zero,neg_zero] using h₁,
    by simpa [id,mul_comm _ (deriv η _)] using h₂⟩

theorem renormalizedStream_continuous {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Continuous (renormalizedStream c g) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg)
      (.of_forall fun y => stream_dist_le_kernelDist hg c y z)
    simpa using ((continuous_kernelBracketL1.tendsto z).dist
      (tendsto_const_nhds (x := (integrable_kernelBracket z).toL1 _))).const_mul |c|

theorem nonlinearTrace_continuous {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) :
    Continuous (nonlinearTrace c g) :=
  (renormalizedStream_continuous hg c).comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hg))

theorem frameMoment_repr {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (γ : ℝ → ℂ) {r : ℝ} (hr : 0 < r) {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    (∫ x, η x * scaledHeight S.f γ r t x) =
      (translatedMoment S.f (fun x => η (x/r)) t (γ t).re - r*(γ t).im*(∫ x, η x))/r^2 := by
  obtain ⟨L,hL⟩ := S.lipschitz
  have h₁ : Integrable (fun x => η x*S.f t ((γ t).re+r*x)) :=
    (hη.1.continuous.mul ((hL t ht).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport hη.2.1.mul_right
  have h₂ := (hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1).mul_const (γ t).im
  simp only [translatedMoment,scaledHeight,← mul_div_assoc,mul_sub,integral_div,
    integral_sub h₁ h₂,integral_mul_const,shiftScale_integral η (S.f t) _ hr]
  field_simp [hr.ne']

theorem translatedMoment_scaled_deriv {η : ℝ → ℝ} (hη : IsTestOn univ η)
    (F : ℝ → ℝ → ℝ) (t v : ℝ) {r : ℝ} (hr : 0 < r) :
    translatedMoment F (deriv (fun x => η (x/r))) t v = ∫ x, deriv η x*F t (v+r*x) := by
  simp only [translatedMoment,scale_test_deriv hη,div_mul_eq_mul_div,integral_div,shiftScale_integral _ _ _ hr,
    mul_div_cancel_left₀ _ hr.ne']

/-- In physical time the moment derivative in the scale-r moving frame has
the factor r⁻¹. Equivalently, rescaling time by r gives G_s = ∂ₓ𝒮_G. -/
theorem translatedGraphLaw {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b))
    (hμ : S.μLower = S.μUpper) {r : ℝ} (hr : 0 < r) {γ : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ
      (frameVelocity (equalStreamCoeff S) (S.f t) r (γ t)) (Icc a b) t)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ x, η x * scaledHeight S.f γ r s x)
      (-(∫ x, deriv η x * nonlinearTrace (equalStreamCoeff S) (scaledHeight S.f γ r t) x)/r) t := by
  let c := equalStreamCoeff S
  let v := γ t
  let ℓ := centeredDrift c (S.f t) v r
  let G := scaledHeight S.f γ r t
  let V := nonlinearTrace c G
  let M := ∫ x, η x
  let ηr := fun x => η (x/r)
  have htI := Ioo_subset_Icc_self ht
  have hd := (hγ t htI).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hα : HasDerivAt (fun t => (γ t).re) ℓ.im t := by
    simpa [frameVelocity,c,v,ℓ,Complex.mul_re,Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hβ : HasDerivAt (fun t => (γ t).im) ℓ.re t := by
    simpa [frameVelocity,c,v,ℓ,Complex.mul_im,Function.comp_def] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hm := translatedGraphMoment_deriv hab S hμ (scale_test hη hr) ht hα
  have hmoment := (hm.sub ((hβ.const_mul r).mul_const M)).div_const (r^2)
  apply (hmoment.congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact frameMoment_repr S hs γ hr hη
  · obtain ⟨L,hL⟩ := S.lipschitz
    obtain ⟨H,hH⟩ := S.bounded
    have hc : Continuous G := by
      have hh := (hL t htI).continuous
      exact ((hh.comp (continuous_const.add ((continuous_const (y := r)).mul continuous_id))).sub continuous_const).div_const r
    have hZ (x : ℝ) : v + r • (⟨x,G x⟩ : ℂ) =
        ⟨v.re+r*x,S.f t (v.re+r*x)⟩ := by
      apply Complex.ext <;> simp [Complex.real_smul,G,scaledHeight,v]
      field_simp [hr.ne']; ring
    let C := correctedStream c (S.f t) v
    have hS (x : ℝ) : physicalTrace S t (v.re+r*x) =
        C + r*V x + r*(x*ℓ.re-G x*ℓ.im) := by
      have hh := centeredStream_eq (hL _ htI).continuous (hH _ htI) c v (⟨x,G x⟩ : ℂ) hr
      rw [hZ] at hh
      change correctedStream c (S.f t) ⟨v.re+r*x,S.f t (v.re+r*x)⟩ =
        C+r*renormalizedStream c (fun y => (S.f t (v.re+r*y)-v.im)/r) ⟨x,G x⟩ + r* _
      simpa only [C,ℓ,Complex.mul_re] using hh
    have hf (x : ℝ) : S.f t (v.re+r*x) = r*G x + v.im := by
      dsimp [G,scaledHeight,v]; field_simp [hr.ne']; ring
    let B := fun x => deriv η x * V x
    let D := fun x => deriv η x * G x
    have hη' := deriv_test hη
    have hint {g : ℝ → ℝ} (h : Continuous g) : Integrable (fun x => deriv η x * g x) :=
      (hη'.1.continuous.mul h).integrable_of_hasCompactSupport hη'.2.1.mul_right
    have hB : Integrable B := hint (nonlinearTrace_continuous hc c)
    have hD : Integrable D := hint hc
    have hX : Integrable (fun x => deriv η x*x) := hint continuous_id
    have hi := hη'.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη'.2.1
    obtain ⟨haff,hx⟩ := integral_test_affine hη
    have hSi : (∫ x, deriv η x * physicalTrace S t (v.re+r*x)) =
        r*(∫ x, B x) + r*((-M)*ℓ.re-(∫ x, D x)*ℓ.im) := by
      have he (x) : deriv η x * physicalTrace S t (v.re+r*x) =
          C*deriv η x + r*B x + r*((deriv η x*x)*ℓ.re - D x*ℓ.im) := by
        rw [hS]; dsimp only [B,D]; ring
      have hadd := integral_add ((hi.const_mul C).add (hB.const_mul r))
        (((hX.mul_const ℓ.re).sub (hD.mul_const ℓ.im)).const_mul r)
      simp only [Pi.add_apply,Pi.sub_apply] at hadd
      simp only [he,hadd,
        integral_add (hi.const_mul C) (hB.const_mul r), integral_const_mul,
        integral_sub (hX.mul_const _) (hD.mul_const _),integral_mul_const,haff,hx,M,mul_zero,zero_add]
    have hFi : (∫ x, deriv η x*S.f t (v.re+r*x)) = r*∫ x, D x := by
      have he (x) : deriv η x*S.f t (v.re+r*x) = r*D x + deriv η x*v.im := by rw [hf]; dsimp only [D]; ring
      simp only [he,integral_add (hD.const_mul _) (hi.mul_const _),integral_const_mul,
        integral_mul_const,haff,zero_mul,add_zero]
    change (-translatedMoment (physicalTrace S) (deriv ηr) t v.re -
      ℓ.im*translatedMoment S.f (deriv ηr) t v.re - r*ℓ.re*M)/r^2 = -(∫ x, B x)/r
    rw [translatedMoment_scaled_deriv hη _ _ _ hr,translatedMoment_scaled_deriv hη _ _ _ hr,hSi,hFi]
    field_simp [hr.ne']; ring

end Muskat.Two
