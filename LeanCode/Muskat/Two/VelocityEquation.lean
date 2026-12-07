module

public import Muskat.Two.Darcy
public import Muskat.Analysis.GreenIdentity

@[expose] public section

/-! The div-curl system and the component Poisson equations for the given
velocity in equal viscosity. All derivatives are paired against global tests. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff Laplacian

namespace Muskat.Two

theorem component_locallyIntegrable {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (A : ℂ →L[ℝ] ℝ) : LocallyIntegrable (fun z => A (S.u t z)) := by
  obtain ⟨_,hK,_⟩ := darcyComponents S ht
  rw [locallyIntegrable_iff]
  intro K h
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr h.measure_lt_top.ne
  exact ((hK K h).2.1.continuousLinearMap_comp A).integrable (by norm_num)

theorem component_test_integrable {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (A : ℂ →L[ℝ] ℝ) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    Integrable (fun z => A (S.u t z) * φ z) :=
  (component_locallyIntegrable S ht A).integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1

theorem divergenceComponents {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    (∫ z, (S.u t z).re * spatialD 1 φ z) + (∫ z, (S.u t z).im * spatialD Complex.I φ z) = 0 := by
  obtain ⟨_,_,h⟩ := darcyComponents S ht
  have hadd := integral_add (component_test_integrable S ht Complex.reCLM (spatialD_test hφ 1))
    (component_test_integrable S ht Complex.imCLM (spatialD_test hφ Complex.I))
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at hadd
  rw [← hadd]
  rw [← (h φ hφ).2.2]
  congr 1
  funext z
  have he (v : ℂ) : v.re • (1 : ℂ) + v.im • Complex.I = v := by
    simp [Complex.real_smul]
  symm
  calc
    _ = (fderiv ℝ φ z) ((S.u t z).re • 1 + (S.u t z).im • Complex.I) := congrArg _ (he _).symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul,spatialD]

theorem integral_partial_zero {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (v : ℂ) :
    (∫ z, spatialD v φ z) = 0 := by
  have hd := spatialD_test hφ v
  have hi := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
  change Integrable (fun x => fderiv ℝ φ x v) at hi
  have hi' := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  simpa [spatialD] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := fun _ : ℂ => (1 : ℝ)) (g := φ) (v := v) (μ := volume) (by simp)
    (by simpa only [one_mul] using hi) (by simpa using hi')
    (fun _ _ => differentiableAt_const _) (fun x _ => hφ.1.differentiable (by simp) x)

/-- In equal viscosity the curl of the actual velocity is the horizontal
distributional derivative of minus the lower-phase density jump divided by μ. -/
theorem equalCurl {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (hμ : S.μLower = S.μUpper) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    S.μLower * (∫ z, (S.u t z).re * spatialD Complex.I φ z) =
      S.μLower * (∫ z, (S.u t z).im * spatialD 1 φ z) +
        (S.ρLower-S.ρUpper) * ∫ z in below (S.f t), spatialD 1 φ z := by
  obtain ⟨L,hL⟩ := S.lipschitz
  have hm := (isOpen_below (hL _ ht).continuous).measurableSet
  have hd := spatialD_test hφ 1
  have hid := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
  have hind : Integrable ((below (S.f t)).indicator (spatialD 1 φ)) := hid.indicator hm
  have hphase (z : ℂ) : (phaseValue (S.f t) S.μLower S.μUpper z * (S.u t z).im +
        phaseValue (S.f t) S.ρLower S.ρUpper z) * fderiv ℝ φ z 1 =
      S.μLower * ((S.u t z).im * spatialD 1 φ z) + S.ρUpper * spatialD 1 φ z +
        (S.ρLower - S.ρUpper) * (below (S.f t)).indicator (spatialD 1 φ) z := by
    by_cases hz : z.im < S.f t z.re
    · simp [spatialD,phaseValue,below,hz,hμ]; ring
    · simp [spatialD,phaseValue,below,hz,hμ]; ring
  have hc := darcyCurl S ht hφ
  dsimp only at hc
  have hi : Integrable (fun z => (S.u t z).im * spatialD 1 φ z) :=
    component_test_integrable S ht Complex.imCLM hd
  have ha := integral_add ((hi.const_mul S.μLower).add (hid.const_mul S.ρUpper))
    (hind.const_mul (S.ρLower-S.ρUpper))
  have hb := integral_add (hi.const_mul S.μLower) (hid.const_mul S.ρUpper)
  simp only [Pi.add_apply] at ha
  simp only [hphase,ha,hb,integral_const_mul,integral_indicator hm,integral_partial_zero hφ,
    mul_zero,add_zero] at hc
  convert hc using 1
  rw [← integral_const_mul]
  congr 1
  funext z
  simp [← hμ,phaseValue,spatialD,mul_assoc]

theorem mixedPartials {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (v w : ℂ) :
    spatialD v (spatialD w φ) = spatialD w (spatialD v φ) := by
  funext z
  have hd := (hφ.1.fderiv_right (m := 1) (by decide)).differentiable (by decide) z
  change fderiv ℝ (fun y => fderiv ℝ φ y w) z v = fderiv ℝ (fun y => fderiv ℝ φ y v) z w
  simp only [fderiv_clm_apply hd (differentiableAt_const _)]
  simp
  exact hφ.1.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- Elimination of the divergence and curl gives the two component Poisson
equations of the supplied equal-viscosity velocity. -/
theorem equalVelocityLaplacian {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (hμ : S.μLower = S.μUpper) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    (S.μLower * ∫ z, (S.u t z).re * (Δ φ) z) =
      (S.ρLower - S.ρUpper) * ∫ z in below (S.f t), spatialD 1 (spatialD Complex.I φ) z ∧
    (S.μLower * ∫ z, (S.u t z).im * (Δ φ) z) =
      -(S.ρLower - S.ρUpper) * ∫ z in below (S.f t), spatialD 1 (spatialD 1 φ) z := by
  have hlap (A : ℂ →L[ℝ] ℝ) :
      (∫ z, A (S.u t z) * (Δ φ) z) = (∫ z, A (S.u t z) * spatialD 1 (spatialD 1 φ) z) +
        ∫ z, A (S.u t z) * spatialD Complex.I (spatialD Complex.I φ) z := by
    simp only [laplacian_eq_spatialD ((hφ.1.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt),
      mul_add,integral_add (component_test_integrable S ht A (spatialD_test (spatialD_test hφ 1) 1))
        (component_test_integrable S ht A (spatialD_test (spatialD_test hφ Complex.I) Complex.I))]
  have hx := divergenceComponents S ht (spatialD_test hφ 1)
  have hy := divergenceComponents S ht (spatialD_test hφ Complex.I)
  have hcx := equalCurl S ht hμ (spatialD_test hφ 1)
  have hcy := equalCurl S ht hμ (spatialD_test hφ Complex.I)
  rw [mixedPartials hφ Complex.I 1] at hx hcx
  have hmx := congrArg (S.μLower * ·) hx
  have hmy := congrArg (S.μLower * ·) hy
  have hre := hlap Complex.reCLM
  have him := hlap Complex.imCLM
  simp only [Complex.reCLM_apply] at hre
  simp only [Complex.imCLM_apply] at him
  constructor
  · rw [hre]
    linarith
  · rw [him]
    linarith

end Muskat.Two
