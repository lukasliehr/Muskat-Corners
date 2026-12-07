module

public import Muskat.Analysis.Comparison
public import Muskat.Analysis.PoissonDisk

@[expose] public section

/-! The submean inequality and the Weyl lemma for continuous weakly harmonic functions. -/

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace Real
open scoped Topology Laplacian

namespace Muskat.Proof

theorem weak_circle_submean {U : Set ℂ} {u : ℂ → ℝ} (hc : ContinuousOn u U)
    (hs : WeakSubharmonic U u) {c : ℂ} {r : ℝ} (hr : 0 < r) (hB : closedBall c r ⊆ U) :
    u c ≤ circleAverage u c r := by
  obtain ⟨v, hvc, hvh, hvu⟩ :=
    poissonDirichletDisk hr (hc.mono (sphere_subset_closedBall.trans hB))
  have hcl := closure_ball c hr.ne'
  have hc' : ContinuousOn u (closure (ball c r)) := hcl ▸ hc.mono hB
  have hh : HarmonicContOnCl v (ball c r) := ⟨hvh, hcl ▸ hvc⟩
  have heq : circleAverage v c r = v c := HarmonicContOnCl.circleAverage_eq (by
    rwa [abs_of_pos hr])
  rw [← circleAverage_congr_sphere (f₁ := v) (f₂ := u) (by rwa [abs_of_pos hr]), heq]
  apply boundedHarmonicComparison_of_weakSubharmonic hc' (hs.mono (ball_subset_closedBall.trans hB))
    _ isOpen_ball isBounded_ball Subset.rfl v hh.2 hvh _ c (mem_ball_self hr)
  intro x hx
  exact (hvu (frontier_ball_subset_sphere hx)).ge

/-- A continuous distributional solution of the homogeneous Laplace equation is harmonic. -/
theorem harmonic_of_weakLap_zero {U : Set ℂ} (hU : IsOpen U) {u : ℂ → ℝ} (hc : ContinuousOn u U)
    (hs : WeakLap U u 0) : HarmonicOnNhd u U := by
  have hpos : WeakSubharmonic U u := hs.subharmonic (Eventually.of_forall (fun _ => le_rfl))
  have hneg : WeakSubharmonic U (-u) := by
    intro φ hφ hn
    have H := hs φ hφ
    simp only [Pi.zero_apply, zero_mul, integral_zero] at H
    simp [neg_mul, integral_neg, H]
  intro x hx
  obtain ⟨r, hr, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  obtain ⟨v, hvc, hvh, hvu⟩ :=
    poissonDirichletDisk hr (hc.mono (sphere_subset_closedBall.trans hB))
  have hcl := closure_ball x hr.ne'
  have hc' : ContinuousOn u (closure (ball x r)) := hcl ▸ hc.mono hB
  have hv' : ContinuousOn v (closure (ball x r)) := hcl ▸ hvc
  have sub := ball_subset_closedBall.trans hB
  have hle := boundedHarmonicComparison_of_weakSubharmonic hc' (hpos.mono sub)
    _ isOpen_ball isBounded_ball Subset.rfl v hv' hvh (fun _ hz =>
      (hvu (frontier_ball_subset_sphere hz)).ge)
  have hge := boundedHarmonicComparison_of_weakSubharmonic hc'.neg (hneg.mono sub)
    _ isOpen_ball isBounded_ball Subset.rfl (-v) hv'.neg hvh.neg (fun _ hz =>
      neg_le_neg (hvu (frontier_ball_subset_sphere hz)).le)
  apply (harmonicAt_congr_nhds (f₂ := v) ?_).mpr (hvh x (mem_ball_self hr))
  filter_upwards [ball_mem_nhds x hr] with y hy using le_antisymm (hle y hy) (neg_le_neg_iff.mp (hge y hy))

end Muskat.Proof
