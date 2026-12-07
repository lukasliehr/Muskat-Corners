module

public import Muskat.Two.StreamEquation

@[expose] public section

/-! Smoothing the discrepancy between the given velocity and the rotated
weak gradient of the explicit stream yields entire classical harmonic fields. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff Laplacian Convolution

namespace Muskat.Two

/-- Pair a translated compact test with a locally integrable field. -/
def testMoment (u φ : ℂ → ℝ) (x : ℂ) : ℝ := ∫ y, u y * φ (y+x)

theorem testMoment_eq_convolution (u φ : ℂ → ℝ) :
    testMoment u φ = (fun z => u (-z)) ⋆[ContinuousLinearMap.mul ℝ ℝ] φ := by
  funext x
  rw [convolution_def,← integral_neg_eq_self (fun z : ℂ => _)]
  simp [testMoment,add_comm]

theorem locallyIntegrable_neg_comp {u : ℂ → ℝ} (hu : LocallyIntegrable u) :
    LocallyIntegrable (fun z => u (-z)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  exact ((volume.measurePreserving_neg).integrableOn_image (Homeomorph.neg ℂ).measurableEmbedding
    (f := u) (s := K)).mp (hu.integrableOn_isCompact (hK.image continuous_neg))

theorem testMoment_smooth {u φ : ℂ → ℝ} (hu : LocallyIntegrable u) (hφ : IsTestOn univ φ) :
    ContDiff ℝ ∞ (testMoment u φ) := by
  rw [testMoment_eq_convolution]
  exact hφ.2.1.contDiff_convolution_right _ (locallyIntegrable_neg_comp hu) hφ.1

theorem testMoment_spatialD {u φ : ℂ → ℝ} (hu : LocallyIntegrable u) (hφ : IsTestOn univ φ)
    (e : ℂ) : spatialD e (testMoment u φ) = testMoment u (spatialD e φ) := by
  rw [testMoment_eq_convolution,testMoment_eq_convolution]
  let L := ContinuousLinearMap.mul ℝ ℝ
  funext x
  have hh := hφ.2.1.hasFDerivAt_convolution_right L (locallyIntegrable_neg_comp hu)
    (hφ.1.of_le (by decide)) x
  change fderiv ℝ _ x e = _
  rw [hh.fderiv,convolution_def,convolution_def]
  have hi := (hφ.2.1.fderiv ℝ).convolutionExists_right (L.precompR ℂ) (locallyIntegrable_neg_comp hu)
    (hφ.1.continuous_fderiv (by simp)) x
  rw [ContinuousLinearMap.integral_apply hi]
  rfl

theorem testMoment_laplacian {u φ : ℂ → ℝ} (hu : LocallyIntegrable u) (hφ : IsTestOn univ φ)
    (x : ℂ) : (Δ (testMoment u φ)) x = testMoment u (Δ φ) x := by
  have hs := (testMoment_smooth hu hφ).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  rw [laplacian_eq_spatialD hs.contDiffAt,testMoment_spatialD hu hφ,testMoment_spatialD hu hφ,
    testMoment_spatialD hu (spatialD_test hφ _),testMoment_spatialD hu (spatialD_test hφ _)]
  have he (v : ℂ) := spatialD_test (spatialD_test hφ v) v
  have hi (v : ℂ) : Integrable (fun y => u y * spatialD v (spatialD v φ) (y+x)) :=
    hu.integrable_smul_right_of_hasCompactSupport (test_translate (he v) x).1.continuous
      (test_translate (he v) x).2.1
  simp only [testMoment,laplacian_eq_spatialD (hφ.1.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt,
    mul_add,integral_add (hi 1) (hi Complex.I)]

theorem spatialD_translate (φ : ℂ → ℝ) (x e : ℂ) :
    spatialD e (fun y => φ (y+x)) = fun y => spatialD e φ (y+x) := by
  funext y
  simp [spatialD,fderiv_comp_add_right]

/-- Physical stream coefficient determined by the common viscosity on a slice. -/
def equalStreamCoeff {I : Set ℝ} (S : TwoFluid I) : ℝ :=
  (S.ρLower-S.ρUpper)/(2*Real.pi*S.μLower)

/-- For each smooth test, both translated moments of the velocity discrepancy
are entire harmonic functions of the translation parameter. -/
theorem equalVelocityResidual_harmonic {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (hμ : S.μLower = S.μUpper) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    let w := correctedStream (equalStreamCoeff S) (S.f t)
    HarmonicOnNhd (testMoment (fun z => (S.u t z).re) φ - testMoment w (spatialD Complex.I φ)) univ ∧
    HarmonicOnNhd (testMoment (fun z => (S.u t z).im) φ + testMoment w (spatialD 1 φ)) univ := by
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  let c := equalStreamCoeff S
  let w := correctedStream c (S.f t)
  let u₁ := fun z => (S.u t z).re
  let u₂ := fun z => (S.u t z).im
  have h₁ : LocallyIntegrable u₁ := component_locallyIntegrable S ht Complex.reCLM
  have h₂ : LocallyIntegrable u₂ := component_locallyIntegrable S ht Complex.imCLM
  have hcw : Continuous w := (continuous_correctedStream S c).comp
    ((continuous_const (y := (⟨t,ht⟩ : I))).prodMk continuous_id)
  have hw := hcw.locallyIntegrable (μ := volume)
  have hcoef : S.μLower*(2*Real.pi*c) = S.ρLower-S.ρUpper := by
    dsimp [c,equalStreamCoeff]
    field_simp [Real.pi_ne_zero,S.viscosities.1.ne']
  have hu₁ := (testMoment_smooth h₁ hφ).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hu₂ := (testMoment_smooth h₂ hφ).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hy := (testMoment_smooth hw (spatialD_test hφ Complex.I)).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hx := (testMoment_smooth hw (spatialD_test hφ 1)).of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)
  have hp (v x : ℂ) : testMoment w (Δ (spatialD v φ)) x =
      (2*Real.pi*c)*(∫ z in below (S.f t), spatialD 1 (spatialD v φ) (z+x)) := by
    have hh := correctedStream_phaseEquation (hL _ ht).continuous (hH _ ht) c
      (test_translate (spatialD_test hφ v) x)
    simpa only [testMoment,laplacian_translate,spatialD_translate] using hh
  have hvel (x : ℂ) := equalVelocityLaplacian S ht hμ (test_translate hφ x)
  simp only [laplacian_translate,spatialD_translate] at hvel
  constructor
  · intro x _
    refine ⟨(hu₁.sub hy).contDiffAt,Eventually.of_forall fun y => ?_⟩
    rw [hu₁.contDiffAt.laplacian_sub hy.contDiffAt,testMoment_laplacian h₁ hφ,
      testMoment_laplacian hw (spatialD_test hφ Complex.I),hp]
    change _ = 0
    apply sub_eq_zero.mpr
    apply (mul_left_cancel₀ S.viscosities.1.ne')
    rw [← mul_assoc,hcoef]
    exact (hvel y).1
  · intro x _
    refine ⟨(hu₂.add hx).contDiffAt,Eventually.of_forall fun y => ?_⟩
    rw [hu₂.contDiffAt.laplacian_add hx.contDiffAt,testMoment_laplacian h₂ hφ,
      testMoment_laplacian hw (spatialD_test hφ 1),hp]
    change _ = 0
    apply eq_neg_iff_add_eq_zero.mp
    apply (mul_left_cancel₀ S.viscosities.1.ne')
    rw [mul_neg,← mul_assoc,hcoef,← neg_mul]
    exact (hvel y).2

end Muskat.Two
