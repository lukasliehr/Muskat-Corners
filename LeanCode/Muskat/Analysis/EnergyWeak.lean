module

public import Muskat.Analysis.EnergySpace

@[expose] public section

/-! # Distributional derivatives of elements of the closed energy space -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient Distributions Topology
namespace Muskat.Proof

/-- The two L² tests paired against a value and a gradient in the weak identity. -/
def derivativeTest {U : Opens ℂ} (φ : 𝓓(U, ℝ)) (e : ℂ) : Lp ℝ 2 (volume : Measure ℂ) :=
  (((φ.contDiff.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
    (φ.hasCompactSupport.fderiv_apply ℝ e)).toLp (fun z => fderiv ℝ (φ : ℂ → ℝ) z e)

def vectorTest {U : Opens ℂ} (φ : 𝓓(U, ℝ)) (e : ℂ) : Lp ℂ 2 (volume : Measure ℂ) :=
  ((φ.continuous.smul continuous_const).memLp_of_hasCompactSupport
    (φ.hasCompactSupport.comp_left (g := fun a : ℝ => a • e) (zero_smul _ _))).toLp
    (fun z => φ z • e)

theorem inner_derivativeTest {U : Opens ℂ} (φ : 𝓓(U, ℝ)) (e : ℂ)
    (u : Lp ℝ 2 (volume : Measure ℂ)) :
    inner ℝ u (derivativeTest φ e) = ∫ z : ℂ, u z * fderiv ℝ (φ : ℂ → ℝ) z e := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hm : MemLp (fun z => fderiv ℝ (φ : ℂ → ℝ) z e) 2 volume :=
    (((φ.contDiff.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      (φ.hasCompactSupport.fderiv_apply ℝ e))
  filter_upwards [hm.coeFn_toLp] with z hz
  change inner ℝ (u z) (derivativeTest φ e z) = _
  rw [show derivativeTest φ e z = fderiv ℝ (φ : ℂ → ℝ) z e from hz]
  simp [mul_comm]

theorem inner_vectorTest {U : Opens ℂ} (φ : 𝓓(U, ℝ)) (e : ℂ)
    (v : Lp ℂ 2 (volume : Measure ℂ)) :
    inner ℝ v (vectorTest φ e) = ∫ z : ℂ, inner ℝ (v z) e * φ z := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  have hmem : MemLp (fun z => φ z • e) 2 volume :=
    (φ.continuous.smul continuous_const).memLp_of_hasCompactSupport
      (φ.hasCompactSupport.comp_left (g := fun a : ℝ => a • e) (zero_smul _ _))
  filter_upwards [hmem.coeFn_toLp] with z hz
  change inner ℝ (v z) (vectorTest φ e z) = _
  rw [show vectorTest φ e z = φ z • e from hz, real_inner_smul_right, mul_comm]

/-- Every pair in H¹₀, extended by zero to the entire plane, satisfies
the directional integration-by-parts identity on global test functions. -/
theorem dirichletSpace_weakGradient {U : Opens ℂ} {w : EnergyPair} (hw : w ∈ dirichletSpace U)
    {V : Opens ℂ} (φ : 𝓓(V, ℝ)) (e : ℂ) :
    (∫ z, w.1 z * fderiv ℝ (φ : ℂ → ℝ) z e) = -∫ z, inner ℝ (w.2 z) e * φ z := by
  rw [← inner_derivativeTest, ← inner_vectorTest]
  let K : Set EnergyPair := {v | inner ℝ v.1 (derivativeTest φ e) =
    -inner ℝ v.2 (vectorTest φ e)}
  have hK : IsClosed K := isClosed_eq (continuous_fst.inner continuous_const)
    (continuous_snd.inner continuous_const).neg
  apply (show closure (↑(testJetLinear U).range : Set EnergyPair) ⊆ K from ?_) hw
  apply closure_minimal _ hK
  rintro _ ⟨ψ,rfl⟩
  change inner ℝ (testJet U ψ).1 _ = -inner ℝ (testJet U ψ).2 _
  rw [inner_derivativeTest,inner_vectorTest]
  have hψ := ψ.continuous.memLp_of_hasCompactSupport (μ := (volume : Measure ℂ)) (p := 2) ψ.hasCompactSupport
  have hi (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g) (hc : HasCompactSupport g) :
      Integrable (fun z => f z * g z) := (hf.mul hg).integrable_of_hasCompactSupport hc.mul_left
  have derivCont (f : 𝓓(V, ℝ)) : Continuous (fun z => fderiv ℝ (f : ℂ → ℝ) z e) :=
    ((f.contDiff.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous
  have pcont : Continuous (fun z => fderiv ℝ (ψ : ℂ → ℝ) z e) :=
    ((ψ.contDiff.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous
  calc
    _ = ∫ z, ψ z * fderiv ℝ (φ : ℂ → ℝ) z e := by
      apply integral_congr_ae
      filter_upwards [hψ.coeFn_toLp] with z hz
      change (testJet U ψ).1 z * _ = _
      rw [show (testJet U ψ).1 z = ψ z from hz]
    _ = -∫ z, fderiv ℝ (ψ : ℂ → ℝ) z e * φ z :=
      integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
        (hi _ _ pcont φ.continuous φ.hasCompactSupport)
        (hi _ _ ψ.continuous (derivCont φ) (φ.hasCompactSupport.fderiv_apply ℝ e))
        (hi _ _ ψ.continuous φ.continuous φ.hasCompactSupport)
        (fun z _ => ψ.contDiff.differentiable (by simp) z)
        (fun z _ => φ.contDiff.differentiable (by simp) z)
    _ = _ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [(gradient_memLp ψ).coeFn_toLp] with z hz
      change _ = inner ℝ ((testJet U ψ).2 z) e * _
      rw [show (testJet U ψ).2 z = ∇ (ψ : ℂ → ℝ) z from hz, inner_gradient_left]

end Muskat.Proof
