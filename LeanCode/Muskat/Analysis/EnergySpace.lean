module

public import Muskat.Analysis.GreenIdentity
public import Muskat.Analysis.EnergyMinimum

@[expose] public section

/-! # The energy space with zero trace

Both components live in global L² after zero extension. The gradient is the
real Hilbert gradient on the complex plane. The smooth Poincaré estimate
passes to the closure by continuity of the two norms.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal ContDiff Gradient Distributions Topology
namespace Muskat.Proof

abbrev EnergyPair := Lp ℝ 2 (volume : Measure ℂ) × Lp ℂ 2 (volume : Measure ℂ)

theorem gradient_memLp {U : Opens ℂ} (φ : 𝓓(U, ℝ)) :
    MemLp (∇ (φ : ℂ → ℝ)) 2 (volume : Measure ℂ) := by
  let T := (toDual ℝ ℂ).symm
  have hc : Continuous (∇ (φ : ℂ → ℝ)) :=
    T.continuous.comp (φ.contDiff.continuous_fderiv (by simp))
  exact hc.memLp_of_hasCompactSupport ((φ.hasCompactSupport.fderiv ℝ).comp_left (map_zero T))

def testJet (U : Opens ℂ) (φ : 𝓓(U, ℝ)) : EnergyPair :=
  ⟨(φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport).toLp φ,
   (gradient_memLp φ).toLp (∇ (φ : ℂ → ℝ))⟩

theorem gradient_test_add {U : Opens ℂ} (φ ψ : 𝓓(U, ℝ)) :
    ∇ (↑(φ+ψ) : ℂ → ℝ) = ∇ (φ : ℂ → ℝ) + ∇ (ψ : ℂ → ℝ) := by
  funext z
  change (toDual ℝ ℂ).symm (fderiv ℝ (fun x => φ x + ψ x) z) = _
  rw [fderiv_fun_add (φ.contDiff.differentiable (by simp) z)
    (ψ.contDiff.differentiable (by simp) z), map_add]
  rfl

theorem gradient_test_smul {U : Opens ℂ} (φ : 𝓓(U, ℝ)) (r : ℝ) :
    ∇ (↑(r • φ) : ℂ → ℝ) = r • ∇ (φ : ℂ → ℝ) := by
  funext z
  change (toDual ℝ ℂ).symm (fderiv ℝ (fun x => r • φ x) z) = _
  rw [fderiv_fun_const_smul (φ.contDiff.differentiable (by simp) z), map_smulₛₗ]
  simp [gradient]

def testJetLinear (U : Opens ℂ) : 𝓓(U, ℝ) →ₗ[ℝ] EnergyPair where
  toFun := testJet U
  map_add' φ ψ := by
    apply Prod.ext
    · exact MemLp.toLp_add (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
        (ψ.continuous.memLp_of_hasCompactSupport ψ.hasCompactSupport)
    · change (gradient_memLp (φ + ψ)).toLp _ = (gradient_memLp φ).toLp _ + (gradient_memLp ψ).toLp _
      rw [← MemLp.toLp_add (gradient_memLp φ) (gradient_memLp ψ)]
      congr 1
      exact gradient_test_add φ ψ
  map_smul' r φ := by
    apply Prod.ext
    · exact MemLp.toLp_const_smul r (φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport)
    · change (gradient_memLp (r • φ)).toLp _ = r • (gradient_memLp φ).toLp _
      rw [← MemLp.toLp_const_smul r (gradient_memLp φ)]
      congr 1
      exact gradient_test_smul φ r

/-- Closure of smooth compact perturbations in the joint value/gradient norm. -/
def dirichletSpace (U : Opens ℂ) : Submodule ℝ EnergyPair := (testJetLinear U).range.topologicalClosure

theorem testJet_mem_dirichletSpace {U : Opens ℂ} (φ : 𝓓(U, ℝ)) :
    testJet U φ ∈ dirichletSpace U := subset_closure (show testJet U φ ∈ (testJetLinear U).range from ⟨φ,rfl⟩)

/-- The dimension-two Sobolev inequality controls the value by the gradient on
a bounded domain, including the punctured disk with a variable hole. -/
theorem poincare_dirichletSpace {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B) (hUB : ↑U ⊆ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ dirichletSpace U, ‖w.1‖ ≤ C * ‖w.2‖ := by
  let A := eLpNormLESNormFDerivOneConst (volume : Measure ℂ) (2 : ℝ)
  let μ : Measure ℂ := volume.restrict B
  let D := μ univ ^ (1 / (1:ℝ≥0∞).toReal - 1 / (2:ℝ≥0∞).toReal)
  have hd : D ≠ ⊤ := by
    dsimp [D,μ]
    apply ENNReal.rpow_ne_top_of_nonneg (by norm_num)
    simpa using hB.measure_ne_top (μ := volume)
  refine ⟨(A:ℝ)*D.toReal, by positivity, ?_⟩
  let closedSet : Set EnergyPair := {w | ‖w.1‖ ≤ (A:ℝ)*D.toReal*‖w.2‖}
  have hclosed : IsClosed closedSet :=
    isClosed_le continuous_fst.norm (continuous_const.mul continuous_snd.norm)
  apply (show closure (↑(testJetLinear U).range : Set EnergyPair) ⊆ closedSet from ?_)
  apply closure_minimal _ hclosed
  rintro _ ⟨φ,rfl⟩
  have hder := φ.contDiff.continuous_fderiv (by simp : (∞ : ℕ∞ω) ≠ 0)
  have hmem : MemLp (fderiv ℝ (φ : ℂ → ℝ)) 2 volume :=
    hder.memLp_of_hasCompactSupport (φ.hasCompactSupport.fderiv ℝ)
  have hsup : Function.support (fderiv ℝ (φ : ℂ → ℝ)) ⊆ B :=
    (support_fderiv_subset ℝ).trans (φ.tsupport_subset.trans hUB)
  have hholder : (2:ℝ≥0).HolderConjugate 2 := by norm_num [NNReal.holderConjugate_iff]
  have h₁ := eLpNorm_le_eLpNorm_fderiv_one (volume : Measure ℂ)
    (φ.contDiff.of_le (by decide : (1:ℕ∞ω) ≤ (↑(⊤ : ℕ∞) : ℕ∞ω))) φ.hasCompactSupport
    (p := 2) (by simpa [Complex.finrank_real_complex] using hholder)
  have h₂ := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (p := 1) (q := 2)
    (by norm_num) hder.aestronglyMeasurable
  change eLpNorm _ 1 (volume.restrict B) ≤ eLpNorm _ 2 (volume.restrict B)*D at h₂
  rw [eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ (φ : ℂ → ℝ)) (s := B) (μ := volume) (p := 1)
        hder.aestronglyMeasurable hsup,
      eLpNorm_restrict_eq_of_support_subset (f := fderiv ℝ (φ : ℂ → ℝ)) (s := B) (μ := volume) (p := 2)
        hder.aestronglyMeasurable hsup] at h₂
  have h₃ : eLpNorm (φ : ℂ → ℝ) 2 volume ≤ A * (eLpNorm (fderiv ℝ (φ : ℂ → ℝ)) 2 volume * D) := by
    apply h₁.trans
    exact mul_le_mul_right h₂ (A : ℝ≥0∞)
  have hnorm : eLpNorm (∇ (φ : ℂ → ℝ)) 2 volume = eLpNorm (fderiv ℝ (φ : ℂ → ℝ)) 2 volume :=
    eLpNorm_congr_norm_ae (((toDual ℝ ℂ).symm.continuous.comp hder).aestronglyMeasurable)
      hder.aestronglyMeasurable (ae_of_all _ fun z => (toDual ℝ ℂ).symm.norm_map _)
  have hfini : (A:ℝ≥0∞) * (eLpNorm (fderiv ℝ (φ : ℂ → ℝ)) 2 volume * D) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hmem.eLpNorm_ne_top hd)
  have H := ENNReal.toReal_mono hfini h₃
  change ‖(testJet U φ).1‖ ≤ (A:ℝ)*D.toReal*‖(testJet U φ).2‖
  simp only [testJet, Lp.norm_toLp, hnorm]
  simpa only [ENNReal.toReal_mul, ENNReal.coe_toReal, mul_assoc, mul_comm D.toReal] using H

end Muskat.Proof
