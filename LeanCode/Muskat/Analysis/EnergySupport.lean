module

public import Muskat.Analysis.EnergySpace

@[expose] public section

/-! # Vanishing of zero-trace fields outside the energy domain -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff Gradient
namespace Muskat.Proof

theorem dirichletSpace_zero_outside {U : Opens ℂ} {v : EnergyPair} (hv : v ∈ dirichletSpace U) :
    ∀ᵐ z ∂(volume : Measure ℂ), z ∉ U → v.1 z = 0 := by
  obtain ⟨a,ha,hat⟩ := mem_closure_iff_seq_limit.mp
    (show v ∈ closure (↑(testJetLinear U).range : Set EnergyPair) from hv)
  choose φ hφ using ha
  obtain ⟨σ,_,hσ⟩ := (tendstoInMeasure_of_tendsto_Lp (continuous_fst.continuousAt.tendsto.comp hat)).exists_seq_tendsto_ae
  have H (n : ℕ) : ⇑(a n).1 =ᵐ[volume] φ n := by
    rw [← hφ n]
    exact ((φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport).coeFn_toLp
  filter_upwards [hσ,ae_all_iff.mpr H] with z hlim hval
  intro hz
  have he (n : ℕ) : (a (σ n)).1 z = 0 := (hval _).trans
    (image_eq_zero_of_notMem_tsupport (fun h => hz ((φ (σ n)).tsupport_subset h)))
  change Tendsto (fun n => (a (σ n)).1 z) atTop (𝓝 (v.1 z)) at hlim
  simp_rw [he] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Muskat.Proof
