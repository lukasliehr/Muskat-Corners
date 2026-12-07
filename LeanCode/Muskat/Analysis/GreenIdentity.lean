module

public import Muskat.Analysis.Weak

@[expose] public section

/-! # The weak Laplacian of a classical function

Integration by parts is local on the support of the test. In particular the
harmonic function can have arbitrary values off the open domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian Topology
namespace Muskat.Proof

/-- Multiply a continuous compact test by a function continuous near its support. -/
theorem integrable_mul_compact {u φ : ℂ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hu : ∀ x ∈ tsupport φ, ContinuousAt u x) :
    Integrable (fun x => u x * φ x) := by
  refine Continuous.integrable_of_hasCompactSupport ?_ hc.mul_left
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ tsupport φ
  · exact (hu x hx).mul hφ.continuousAt
  · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hx] with y hy
    simp [show φ y = 0 from hy]

/-- Evaluation of the real derivative in a constant spatial direction. -/
def spatialD (v : ℂ) (u : ℂ → ℝ) (x : ℂ) : ℝ := fderiv ℝ u x v

theorem spatialD_contDiffAt {u : ℂ → ℝ} {x : ℂ} {n m : ℕ∞ω}
    (hu : ContDiffAt ℝ n u x) (h : m + 1 ≤ n) (v : ℂ) :
    ContDiffAt ℝ m (spatialD v u) x :=
  (hu.fderiv_right h).clm_apply contDiffAt_const

theorem spatialD_tsupport_subset (v : ℂ) (u : ℂ → ℝ) :
    tsupport (spatialD v u) ⊆ tsupport u := tsupport_fderiv_apply_subset ℝ v

theorem spatialD_test {U : Set ℂ} {φ : ℂ → ℝ} (hφ : IsTestOn U φ) (v : ℂ) :
    IsTestOn U (spatialD v φ) :=
  ⟨(hφ.1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const,
    hφ.2.1.fderiv_apply ℝ v, (spatialD_tsupport_subset v φ).trans hφ.2.2⟩

theorem laplacian_eq_spatialD {u : ℂ → ℝ} {x : ℂ} (hu : ContDiffAt ℝ 2 u x) :
    (Δ u) x = spatialD 1 (spatialD 1 u) x + spatialD Complex.I (spatialD Complex.I u) x := by
  have hd := (hu.fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hh (v : ℂ) : spatialD v (spatialD v u) x = fderiv ℝ (fderiv ℝ u) x v v := by
    change fderiv ℝ (fun y => (fderiv ℝ u y) v) x v = _
    rw [fderiv_clm_apply hd (differentiableAt_const _)]
    simp
  rw [hh, hh, laplacian_eq_iteratedFDeriv_complexPlane]
  simp [iteratedFDeriv_two_apply]

theorem integral_spatialD_twice {U : Set ℂ} {u φ : ℂ → ℝ}
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hφ : IsTestOn U φ) (v : ℂ) :
    (∫ x, u x * spatialD v (spatialD v φ) x) =
      ∫ x, spatialD v (spatialD v u) x * φ x := by
  have ht := spatialD_test hφ v
  have htt := spatialD_test ht v
  have du (x) (hx : x ∈ U) := spatialD_contDiffAt (hu x hx) (m := 1) (by decide) v
  have ddu (x) (hx : x ∈ U) := spatialD_contDiffAt (du x hx) (m := 0) (by decide) v
  have hi {a h : ℂ → ℝ} (hh : IsTestOn U h)
      (ha : ∀ x ∈ U, ContinuousAt a x) : Integrable (fun x => a x * h x) :=
    integrable_mul_compact hh.1.continuous hh.2.1 fun x hx => ha x (hh.2.2 hx)
  have byParts₁ : (∫ x, u x * spatialD v (spatialD v φ) x) =
      - ∫ x, spatialD v u x * spatialD v φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hi ht fun x hx => (du x hx).continuousAt) (hi htt fun x hx => (hu x hx).continuousAt)
      (hi ht fun x hx => (hu x hx).continuousAt)
      (fun x hx => (hu x (ht.2.2 hx)).differentiableAt (by decide))
      (fun x _ => ht.1.differentiable (by simp) x)
  have byParts₂ : (∫ x, spatialD v u x * spatialD v φ x) =
      - ∫ x, spatialD v (spatialD v u) x * φ x :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      (hi hφ fun x hx => (ddu x hx).continuousAt) (hi ht fun x hx => (du x hx).continuousAt)
      (hi hφ fun x hx => (du x hx).continuousAt)
      (fun x hx => (du x (hφ.2.2 hx)).differentiableAt (by decide))
      (fun x _ => hφ.1.differentiable (by simp) x)
  rw [byParts₁, byParts₂, neg_neg]

/-- Green's test identity for functions classically C² near each point of U. -/
theorem weakLap_of_contDiffAt {U : Set ℂ} (hU : MeasurableSet U) {u : ℂ → ℝ}
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) : WeakLap U u (Δ u) := by
  intro φ hφ
  let dd (v : ℂ) (f : ℂ → ℝ) := spatialD v (spatialD v f)
  have ht (v : ℂ) := spatialD_test (spatialD_test hφ v) v
  have hu₀ (v : ℂ) (x) (hx : x ∈ U) : ContinuousAt (dd v u) x :=
    (spatialD_contDiffAt (spatialD_contDiffAt (hu x hx) (m := 1) (by decide) v)
        (m := 0) (by decide) v).continuousAt
  have i₁ (v : ℂ) : Integrable (fun x => u x * dd v φ x) :=
    integrable_mul_compact (ht v).1.continuous (ht v).2.1
      fun x hx => (hu x ((ht v).2.2 hx)).continuousAt
  have i₂ (v : ℂ) : Integrable (fun x => dd v u x * φ x) :=
    integrable_mul_compact hφ.1.continuous hφ.2.1 fun x hx => hu₀ v x (hφ.2.2 hx)
  have whole₁ (v : ℂ) : (∫ x in U, u x * dd v φ x) = ∫ x, u x * dd v φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    dsimp only [dd]
    rw [(notMem_tsupport_iff_eventuallyEq.mp (fun h => hx ((ht v).2.2 h))).eq_of_nhds]
    simp
  have whole₂ (v : ℂ) : (∫ x in U, dd v u x * φ x) = ∫ x, dd v u x * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [(notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hφ.2.2 h))).eq_of_nhds]
    simp
  have hφlap (x : ℂ) : (Δ φ) x = dd 1 φ x + dd Complex.I φ x :=
    laplacian_eq_spatialD ((hφ.1.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt)
  calc
    _ = ∫ x in U, u x * dd 1 φ x + u x * dd Complex.I φ x := by simp only [hφlap, mul_add]
    _ = (∫ x, u x * dd 1 φ x) + ∫ x, u x * dd Complex.I φ x := by
      rw [integral_add (i₁ 1).integrableOn (i₁ Complex.I).integrableOn, whole₁, whole₁]
    _ = (∫ x, dd 1 u x * φ x) + ∫ x, dd Complex.I u x * φ x := by
      rw [integral_spatialD_twice hu hφ, integral_spatialD_twice hu hφ]
    _ = ∫ x in U, dd 1 u x * φ x + dd Complex.I u x * φ x := by
      rw [integral_add (i₂ 1).integrableOn (i₂ Complex.I).integrableOn, whole₂, whole₂]
    _ = ∫ x in U, (Δ u) x * φ x := by
      apply setIntegral_congr_fun hU
      intro x hx
      dsimp only
      rw [laplacian_eq_spatialD (hu x hx), add_mul]

  rfl

theorem weakLap_zero_of_harmonic {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ}
    (hu : HarmonicOnNhd u U) : WeakLap U u 0 := by
  intro φ hφ
  rw [weakLap_of_contDiffAt hU.measurableSet (fun x hx => (hu x hx).1) φ hφ]
  apply setIntegral_congr_fun hU.measurableSet
  intro x hx
  dsimp only
  rw [(hu x hx).2.eq_of_nhds]

end Muskat.Proof
