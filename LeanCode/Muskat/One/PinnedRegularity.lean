module

public import Muskat.One.ObstacleBounds
public import Muskat.One.ObstacleEquation
public import Muskat.Analysis.PoissonRegularity

@[expose] public section

/-! # Regularity of the pinned and unpinned Poisson obstacles -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff
namespace Muskat.Proof

/-- The continuous representative of the variational obstacle. The source
equals the prescribed load on its open positive set. -/
theorem exists_pinned_obstacle {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B) (hUB : ↑U ⊆ B)
    {s : ℝ} (hs : 0 ≤ s) (l : 𝓓((⊤ : Opens ℂ),ℝ)) (hl : ∀ z, l z ∈ Icc 0 s)
    (b : RealField) (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ∈ Icc 0 1) :
    ∃ (v : EnergyPair) (u : ℂ → ℝ) (h : RealField),
      v ∈ affineEnergy U (testJet ⊤ l) ∧ IsMinOn (relaxedObstacleEnergy b) (affineEnergy U (testJet ⊤ l)) v ∧
      u =ᵐ[volume] v.1 ∧ ContDiffOn ℝ 1 u U ∧ (∀ z ∈ U, u z ∈ Icc 0 s) ∧
      (∀ᵐ z ∂(volume : Measure ℂ), h z ∈ Icc 0 (b z)) ∧ WeakLap U u h ∧
      (∀ᵐ z ∂(volume : Measure ℂ), 0 < u z → h z = b z) := by
  have hn : 0 ≤ b := (Lp.coeFn_nonneg _).mp (hb.mono fun _ hz => hz.1)
  obtain ⟨v,⟨hv,hm⟩,_⟩ := existsUnique_relaxed_minimizer hB hUB (testJet ⊤ l) b hn
  obtain ⟨h,hh₁,hh₂,he,hp⟩ := relaxed_obstacle_equation (testJet_mem_dirichletSpace l) hn hv hm
  have HH : ∀ᵐ z ∂(volume : Measure ℂ), h z ∈ Icc 0 (b z) :=
    ((Lp.coeFn_nonneg _).mpr hh₁).and ((Lp.coeFn_le _ _).mpr hh₂)
  obtain ⟨u,hu,cu,hbound⟩ := bounded_poisson_representative U.isOpen
    ((Lp.memLp v.1).locallyIntegrable (by norm_num)) ((Lp.memLp h).locallyIntegrable (by norm_num))
    he hs (relaxed_minimizer_bounds hB hUB hs l hl hn hv hm)
    ((HH.and hb).mono fun _ hz => ⟨hz.1.1,hz.1.2.trans hz.2.2⟩)
  refine ⟨v,u,h,hv,hm,hu,cu,hbound,HH,?_,?_⟩
  · intro φ hφ
    rw [← he φ hφ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hu] with z hz
    rw [hz]
  · filter_upwards [hu,hp] with z huz hz using huz.symm ▸ hz.1

end Muskat.Proof
