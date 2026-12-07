module

public import Muskat.Two.TraceTransport

@[expose] public section

/-! The spatial flux in the transport equation is exactly the derivative
of the stream trace, including the contribution from the vertical cutoff. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

def tensorTest (η β : ℝ → ℝ) (z : ℂ) : ℝ := η z.re * β z.im

theorem tensorTest_compact {η β : ℝ → ℝ} (hη : HasCompactSupport η) (hβ : HasCompactSupport β) :
    HasCompactSupport (tensorTest η β) := by
  let A (p : ℝ × ℝ) := η p.1 * β p.2
  have ha : HasCompactSupport A := by
    apply HasCompactSupport.intro (hη.isCompact.prod hβ.isCompact)
    rintro ⟨x,y⟩ h
    by_cases hx : x ∈ tsupport η
    · have hy : y ∉ tsupport β := fun hh => h ⟨hx,hh⟩
      simp only [A,image_eq_zero_of_notMem_tsupport hy,mul_zero]
    · simp only [A,image_eq_zero_of_notMem_tsupport hx,zero_mul]
  exact ha.comp_homeomorph Complex.equivRealProdCLM.toHomeomorph

theorem tensorTest_test {η β : ℝ → ℝ} (hη : IsTestOn univ η) (hβ : IsTestOn univ β) :
    IsTestOn univ (tensorTest η β) := ⟨(hη.1.comp Complex.reCLM.contDiff).mul (hβ.1.comp Complex.imCLM.contDiff),
      tensorTest_compact hη.2.1 hβ.2.1,subset_univ _⟩

theorem tensorTest_partials {η β : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hβ : ContDiff ℝ ∞ β) (z : ℂ) :
    spatialD 1 (tensorTest η β) z = deriv η z.re * β z.im ∧
    spatialD Complex.I (tensorTest η β) z = η z.re * deriv β z.im := by
  have hx := ((hη.differentiable (by simp) z.re).hasDerivAt.hasFDerivAt.comp z Complex.reCLM.hasFDerivAt)
  have hy := ((hβ.differentiable (by simp) z.im).hasDerivAt.hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)
  have hh := (hx.mul hy).fderiv
  change (fderiv ℝ ((η ∘ Complex.re)*(β ∘ Complex.im)) z) 1 = _ ∧
    (fderiv ℝ ((η ∘ Complex.re)*(β ∘ Complex.im)) z) Complex.I = _
  rw [hh]
  simp [mul_comm]

theorem deriv_test {η : ℝ → ℝ} (hη : IsTestOn univ η) : IsTestOn univ (deriv η) :=
  ⟨(contDiff_infty_iff_deriv.mp hη.1).2,hη.2.1.deriv,subset_univ _⟩

def verticalProfile (H : ℝ) (hH : 0 ≤ H) : ContDiffBump (0:ℝ) :=
  ⟨H+2,H+3,by linarith,by linarith⟩

def lowerProfileDeriv (H : ℝ) (hH : 0 ≤ H) (y : ℝ) :=
  deriv (verticalProfile H hH) y * Real.smoothTransition (H+1-y)

theorem verticalProfile_test (H : ℝ) (hH : 0 ≤ H) :
    IsTestOn univ (verticalProfile H hH : ℝ → ℝ) :=
  ⟨ContDiffBump.contDiff _,ContDiffBump.hasCompactSupport _, subset_univ _⟩

theorem lowerProfileDeriv_test (H : ℝ) (hH : 0 ≤ H) : IsTestOn univ (lowerProfileDeriv H hH) := by
  have hd := deriv_test (verticalProfile_test H hH)
  exact ⟨hd.1.mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)),hd.2.1.mul_right,subset_univ _⟩

theorem verticalProfile_one {H : ℝ} (hH : 0 ≤ H) {y : ℝ} (hy : |y| ≤ H+2) :
    verticalProfile H hH y = 1 :=
  (verticalProfile H hH).one_of_mem_closedBall (by simpa only [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs,verticalProfile]
    using hy)

theorem lowerProfile_indicator {H : ℝ} (hH : 0 ≤ H) {g : ℝ → ℝ} (hb : ∀ x, |g x| ≤ H) (z : ℂ) :
    (below g).indicator (fun z : ℂ => deriv (verticalProfile H hH) z.im) z = lowerProfileDeriv H hH z.im := by
  have h := abs_le.mp (hb z.re)
  by_cases hz : z ∈ below g
  · have hy : z.im < g z.re := hz
    rw [indicator_of_mem hz,lowerProfileDeriv,Real.smoothTransition.one_of_one_le (by linarith),mul_one]
  rw [indicator_of_notMem hz,lowerProfileDeriv]
  by_cases h' : H+1 ≤ z.im
  · rw [Real.smoothTransition.zero_of_nonpos (by linarith),mul_zero]
  · have hy : g z.re ≤ z.im := le_of_not_gt hz
    have hh : |z.im| < H+2 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hloc : (verticalProfile H hH : ℝ → ℝ) =ᶠ[𝓝 z.im] fun _ => 1 :=
      (continuous_abs.continuousAt.eventually_lt_const hh).mono (fun y hy => verticalProfile_one hH hy.le)
    rw [hloc.deriv_eq,deriv_const,zero_mul]

/-- At fixed time the spatial transport flux tested against η(x)β(y) equals
the negative integral of the stream trace times η'. -/
theorem graphFlux_of_stream {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I) {w : ℂ → ℝ} (hw : Continuous w) (hstream : IsPhysicalStream (S.u t) w)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ x, |S.f t x| ≤ H) {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    let β := verticalProfile H hH
    let D := below (S.f t)
    (∫ z in D, (S.u t z).re * (deriv η z.re * β z.im)) +
        (∫ z in D, (S.u t z).im * (η z.re * deriv β z.im)) =
      -(∫ x : ℝ, w ⟨x,S.f t x⟩ * deriv η x) := by
  let β := (verticalProfile H hH : ℝ → ℝ)
  let α := lowerProfileDeriv H hH
  let D := below (S.f t)
  obtain ⟨L,hL⟩ := S.lipschitz
  have hD : MeasurableSet D := (isOpen_below (hL _ ht).continuous).measurableSet
  have heq (F : ℂ → ℝ) : (∫ z in D, F z * deriv β z.im) = ∫ z : ℂ, F z * α z.im := by
    rw [← integral_indicator hD]
    congr 1
    funext z
    have h0 := lowerProfile_indicator hH hb z
    change D.indicator (fun z : ℂ => deriv β z.im) z = α z.im at h0
    by_cases hz : z ∈ D
    · simp only [indicator_of_mem hz] at h0 ⊢
      rw [← h0]
    · simp only [indicator_of_notMem hz] at h0 ⊢
      rw [← h0,mul_zero]
  have hβ := verticalProfile_test H hH
  have hα := lowerProfileDeriv_test H hH
  have hη' := deriv_test hη
  have hh := verticalTrace_of_stream S ht hw hstream (tensorTest_test hη' hβ)
  have haux := (hstream (tensorTest_test hη hα)).2
  have h1 (z : ℂ) := (tensorTest_partials hη'.1 hβ.1 z).2
  have h2 (z : ℂ) := (tensorTest_partials hη.1 hα.1 z).1
  dsimp only at hh haux ⊢
  simp only [h1,tensorTest] at hh
  simp only [h2,tensorTest] at haux
  have hone (x : ℝ) : β (S.f t x) = 1 := verticalProfile_one hH ((hb _).trans (by linarith))
  change (∫ z in D, (S.u t z).re*(deriv η z.re*β z.im)) =
    (∫ z in D, w z*(deriv η z.re*deriv β z.im)) -
      ∫ x : ℝ, w ⟨x,S.f t x⟩*(deriv η x*β (S.f t x)) at hh
  change (∫ z, (S.u t z).im*(η z.re*α z.im)) = -(∫ z, w z*(deriv η z.re*α z.im)) at haux
  change (∫ z in D, (S.u t z).re*(deriv η z.re*β z.im)) +
    (∫ z in D, (S.u t z).im*(η z.re*deriv β z.im)) = _
  simp only [hone,mul_one] at hh
  rw [hh,show (∫ z in D, w z*(deriv η z.re*deriv β z.im)) = (∫ z, w z*(deriv η z.re*α z.im)) by
    simpa only [mul_assoc] using heq (fun z => w z*deriv η z.re),
    show (∫ z in D, (S.u t z).im*(η z.re*deriv β z.im)) = (∫ z, (S.u t z).im*(η z.re*α z.im)) by
    simpa only [mul_assoc] using heq (fun z => (S.u t z).im*η z.re),haux]
  ring

theorem graphFlux {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I) (hμ : S.μLower = S.μUpper)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ x, |S.f t x| ≤ H) {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    let β := verticalProfile H hH
    let D := below (S.f t)
    let w := correctedStream (equalStreamCoeff S) (S.f t)
    (∫ z in D, (S.u t z).re * (deriv η z.re * β z.im)) +
        (∫ z in D, (S.u t z).im * (η z.re * deriv β z.im)) =
      -(∫ x : ℝ, w ⟨x,S.f t x⟩ * deriv η x) :=
  graphFlux_of_stream S ht ((continuous_correctedStream S _).comp
    ((continuous_const (y := (⟨t,ht⟩ : I))).prodMk continuous_id)) (fun h => equalSelection S ht hμ h) hH hb hη

end Muskat.Two
