module

public import Muskat.One.StaticAssembly
public import Muskat.One.ReleasedAnalytic

@[expose] public section

/-! # The finite and divergent alternatives of the pressure criterion -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof

theorem criterion_of_contact_estimate (S : OneFluid) {x₀ mL mR R : ℝ}
    (hs : InitialSides (S.f 0) x₀ mL mR) (hR : 0 < R)
    (C : CornerChart (S.f 0) x₀) (hC : IsPressureCoordinate S x₀ C.F) (E : ContactEstimate S x₀ C.F) :
    let T := S.releaseTime x₀
    let P := accumulation (S.p 0) (apex (S.f 0) x₀)
    (P R < ⊤ → 0 < T ∧ (∀ t ∈ Icc 0 T, S.f t x₀ = S.f 0 x₀) ∧
      ∀ t ∈ Ioo 0 T, ¬ DifferentiableAt ℝ (S.f t) x₀) ∧
    (P R = ⊤ → T = 0 ∧ ∃ a b : ℝ, x₀ ∈ Ioo a b ∧
      ∀ t > 0, AnalyticOnNhd ℝ (S.f t) (Ioo a b)) := by
  intro T P
  refine ⟨?_,pressure_criterion_divergent S hs hR⟩
  intro hp
  exact ⟨E.wait_of_finite C hC hs hR hp,fun _ ht => (release_interval S ht.1).1.mp ht.2,
    fun _ ht => waiting_nondiff S ht.1.le ht.2⟩

end Muskat.Proof
