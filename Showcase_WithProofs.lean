import Muskat.One.ExteriorAssembly
import Muskat.One.Criterion
import Muskat.One.LoadConclusions
import Muskat.One.Rigidity
import Muskat.One.ReleaseTests
import Muskat.One.WaitingAngle
import Muskat.One.ChartHomeomorph
import Muskat.Two.CornerTimes
import Muskat.Two.EqualEvents

/-! # Waiting and smoothing of Muskat corners

The statements of `Showcase.lean` are proved in the order of `Results/results.pdf`. Their hypotheses
use the definitions in `Muskat.Definitions`, reproduced in the standalone
`Showcase.lean`. The proof of each statement uses the results in `LeanCode/Muskat`.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat

private theorem exists_chart_and_estimate (S : OneFluid) {x₀ mL mR : ℝ}
    (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ C : Proof.CornerChart (S.f 0) x₀, IsPressureCoordinate S x₀ C.F ∧ Nonempty (Proof.ContactEstimate S x₀ C.F) := by
  obtain ⟨C,hC⟩ := Proof.exists_normalized_cornerChart S x₀
  obtain ⟨static⟩ := Proof.static_estimate_of_exterior C hC hs (C.exterior_cost_estimate hC hs)
  exact ⟨C,hC,static.contactEstimate C hs⟩

/-- Theorem 1.2. The pressure criterion. Let f₀ = f(0,·) be smooth on both sides of x₀ with
side slopes m_L and m_R, and let c = (x₀, f₀(x₀)). Further, let T be the release time at
x₀ and let 𝓟(R) = ∫₀ᴿ p₀(c − r e_y) r⁻³ dr with R > 0.

1. If 𝓟(R) < ∞, then T > 0 and f(t,x₀) = f₀(x₀) for 0 ≤ t ≤ T. Moreover, f(t,·) is not
   differentiable at x₀ for 0 < t < T.
2. If 𝓟(R) = ∞, then T = 0, and there is an interval (a,b) containing x₀ such that f(t,·)
   is real analytic on (a,b) for every t > 0.

Since h(t,·) = f(t,·) − t, the second alternative holds for the physical height as well. -/
theorem pressure_criterion (S : OneFluid) {x₀ mL mR R : ℝ}
    (hsides : InitialSides (S.f 0) x₀ mL mR) (hR : 0 < R) :
    let T := S.releaseTime x₀
    let P := accumulation (S.p 0) (apex (S.f 0) x₀)
    (P R < ⊤ → 0 < T ∧ (∀ t ∈ Icc 0 T, S.f t x₀ = S.f 0 x₀) ∧
      ∀ t ∈ Ioo 0 T, ¬ DifferentiableAt ℝ (S.f t) x₀) ∧
    (P R = ⊤ → T = 0 ∧ ∃ a b : ℝ, x₀ ∈ Ioo a b ∧
      ∀ t > 0, AnalyticOnNhd ℝ (S.f t) (Ioo a b)) := by
  obtain ⟨C,hC,⟨E⟩⟩ := exists_chart_and_estimate S hsides
  exact Proof.criterion_of_contact_estimate S hsides hR C hC E

/-- Corollary 1.3. If ω > π/2, then the second alternative of Theorem 1.2 holds.
In particular, T > 0 implies ω ≤ π/2. -/
theorem obtuse_corner_smooths (S : OneFluid) {x₀ mL mR : ℝ}
    (hsides : InitialSides (S.f 0) x₀ mL mR) (hω : Real.pi / 2 < opening mL mR) :
    S.releaseTime x₀ = 0 ∧ ∃ a b : ℝ, x₀ ∈ Ioo a b ∧
      ∀ t > 0, AnalyticOnNhd ℝ (S.f t) (Ioo a b) := by
  have hT : ¬ 0 < S.releaseTime x₀ := fun h =>
    absurd (Proof.waiting_opening S hsides h) (not_le.mpr hω)
  obtain ⟨finite, divergent⟩ := pressure_criterion S hsides one_pos
  have hP : accumulation (S.p 0) (apex (S.f 0) x₀) 1 = ⊤ := by
    by_contra h
    exact hT (finite (lt_top_iff_ne_top.mpr h)).1
  exact divergent hP

/-- Theorem 1.4. Exact initial-data release time. For every x₀ ∈ ℝ, the release time T at
c = (x₀, f₀(x₀)) satisfies T = inf Q(Σ)/P(Σ), where the infimum is taken over all test
regions Σ with P(Σ) > 0. -/
theorem exact_initial_data_release_time (S : OneFluid) (x₀ : ℝ) :
    let c := apex (S.f 0) x₀
    S.releaseTime x₀ = sInf {ratio : ℝ |
      ∃ Ω : ReleaseTest (below (S.f 0)) (S.p 0) c, 0 < Ω.a c ∧ ratio = Ω.q c / Ω.a c} := by
  dsimp only
  apply Proof.infByTests
  · intro r hr
    obtain ⟨Ω, ha, hr⟩ := hr
    rw [hr]
    exact (le_div_iff₀ ha).mpr (Proof.budget S x₀ Ω)
  · intro s hs
    obtain ⟨Ω, ha, hlt⟩ := Proof.strictTest S x₀ hs
    exact ⟨_, ⟨Ω, ha, rfl⟩, hlt⟩

/-- Lemma 1.5. Every point of the initial graph has a pressure coordinate. -/
theorem pressure_coordinate_exists (S : OneFluid) (x₀ : ℝ) :
    ∃ F : ℂ → ℂ, IsPressureCoordinate S x₀ F := by
  exact Proof.exists_pressureCoordinate S x₀

/-- Theorem 1.6. Pressure amplification up to release. Let c = (x₀, f₀(x₀)) be a corner,
which means m_L ≠ m_R, with release time T > 0. Further, let F be a pressure coordinate at
c and let A_r = c − r e_y. Then there exist C > 0 and r₁ > 0 with the following properties.

1. We have Λ(t) < ∞ for 0 ≤ t < T and Λ(t) = ∞ for t ≥ T. On [0,T), the function Λ is
   convex and nondecreasing, and Λ(t) → ∞ as t ↑ T.
2. For 0 < t < T and 0 < r ≤ r₁, we have t p₀(A_r) ≤ v(t,A_r) ≤ C Λ(t) p₀(A_r). For
   0 ≤ s < t < T and 0 < r ≤ r₁, we have p₀(A_r) ≤ p(s,A_r) ≤ C Λ(t) p₀(A_r)/(t − s).
3. For every R > 0, the accumulation 𝓟ₜ(R) is nondecreasing in t ≥ 0. Moreover,
   𝓟₀(r₁) ≤ 𝓟ₜ(r₁) < ∞ for 0 ≤ t < T, 𝓟_T(r₁) = ∞, and 𝓟ₜ(r₁) → ∞ as t ↑ T.

Since Λ is finite on [0,T), the real number `(Λ t).toReal` is its value there. -/
theorem pressure_amplification_up_to_release (S : OneFluid) {x₀ mL mR : ℝ}
    (hsides : InitialSides (S.f 0) x₀ mL mR) (hcorner : mL ≠ mR)
    (hwait : 0 < S.releaseTime x₀) {F : ℂ → ℂ} (hF : IsPressureCoordinate S x₀ F) :
    let T := S.releaseTime x₀
    let c := apex (S.f 0) x₀
    let A := sample c
    let v := potential S.p
    let p₀ := S.p 0
    let Λ := loadFactor S F
    let P := fun t => accumulation (S.p t) c
    ∃ C > 0, ∃ r₁ > 0,
      -- (1) The load factor up to and at release.
      (∀ t ∈ Ico 0 T, Λ t < ⊤) ∧ (∀ t ≥ T, Λ t = ⊤) ∧
      ConvexOn ℝ (Ico 0 T) (fun t => (Λ t).toReal) ∧ MonotoneOn Λ (Ico 0 T) ∧
      Tendsto Λ (𝓝[<] T) (𝓝 ⊤) ∧
      -- (2) Bounds for integrated and instantaneous pressure at Aᵣ.
      (∀ t ∈ Ioo 0 T, ∀ r ∈ Ioc 0 r₁,
        t * p₀ (A r) ≤ v t (A r) ∧ v t (A r) ≤ C * (Λ t).toReal * p₀ (A r)) ∧
      (∀ t ∈ Ioo 0 T, ∀ s ∈ Ico 0 t, ∀ r ∈ Ioc 0 r₁,
        p₀ (A r) ≤ S.p s (A r) ∧ S.p s (A r) ≤ C * (Λ t).toReal / (t - s) * p₀ (A r)) ∧
      -- (3) The current pressure accumulation.
      (∀ R > 0, MonotoneOn (fun t => P t R) (Ici 0)) ∧
      (∀ t ∈ Ico 0 T, P 0 r₁ ≤ P t r₁ ∧ P t r₁ < ⊤) ∧
      P T r₁ = ⊤ ∧ Tendsto (fun t => P t r₁) (𝓝[<] T) (𝓝 ⊤) := by
  obtain ⟨C,hC,⟨E⟩⟩ := exists_chart_and_estimate S hsides
  exact Proof.pressure_amplification_of_contact_estimate S hsides hcorner hwait hF C hC E

/-- Theorem 1.7. Tangent rigidity and the last contact angle. Let c = (x₀, f₀(x₀)) be a
corner, which means m_L ≠ m_R, with release time T > 0.

1. For every 0 ≤ t < T, we have ∂ₓf(s,x) → m_L as x ↑ x₀ and ∂ₓf(s,x) → m_R as x ↓ x₀,
   uniformly in s ∈ [0,t].
2. We have ∂ₓf(T,x) → −1/m_R as x ↑ x₀ and ∂ₓf(T,x) → −1/m_L as x ↓ x₀. These slopes give
   the opening π − ω and the bisector of the initial corner.
3. For every t > T, the function f(t,·) is real analytic at x₀.

Since T > 0, Corollary 1.3 gives ω ≤ π/2 and therefore m_L > 0 > m_R. -/
theorem tangent_rigidity_and_last_contact_angle (S : OneFluid) {x₀ mL mR : ℝ}
    (hsides : InitialSides (S.f 0) x₀ mL mR) (hcorner : mL ≠ mR)
    (hwait : 0 < S.releaseTime x₀) :
    let T := S.releaseTime x₀
    (∀ t ∈ Ico 0 T,
      SlopesApproach S.f (Icc 0 t) (𝓝[<] x₀) mL ∧
      SlopesApproach S.f (Icc 0 t) (𝓝[>] x₀) mR) ∧
    (let mL' := -1 / mR
     let mR' := -1 / mL
     SlopesApproach S.f {T} (𝓝[<] x₀) mL' ∧ SlopesApproach S.f {T} (𝓝[>] x₀) mR' ∧
     opening mL' mR' = Real.pi - opening mL mR ∧ bisector mL' mR' = bisector mL mR) ∧
    (∀ t > T, AnalyticAt ℝ (S.f t) x₀) := by
  obtain ⟨C,hC,⟨E⟩⟩ := exists_chart_and_estimate S hsides
  exact Proof.tangent_rigidity_of_contact_estimate S C hC E hsides hcorner hwait

/-- Theorem 2.2. Exclusion of persistent two-fluid corners. Let S be a two-fluid flow on
I = [a,b] with a < b. Further, let 𝓔 ⊆ I × ℝ be the set of all corners (t,x), and let
𝓒 ⊆ I be the set of all times t such that (t,x) ∈ 𝓔 for some x ∈ ℝ. Then 𝓒 is meagre in I
and I ∖ 𝓒 is dense in I. If μ₋ = μ₊, then 𝓔 is countable. -/
theorem exclusion_of_persistent_two_fluid_corners {a b : ℝ} (hab : a < b)
    (S : TwoFluid (Icc a b)) :
    let I := Icc a b
    let events : Set (I × ℝ) := {w | IsCorner (S.f w.1) w.2}
    let times := Prod.fst '' events
    IsMeagre times ∧ Dense timesᶜ ∧ (S.μLower = S.μUpper → events.Countable) := by
  let E : Set (Icc a b × ℝ) := {w | IsCorner (S.f w.1) w.2}
  have unequal := Two.unequalTimes hab S
  have equal := Two.equalEvents hab S
  obtain ⟨hdense, hmeagre⟩ := Two.categoryFinish hab E ((eq_or_ne S.μLower S.μUpper).elim
    (fun h => Or.inr (equal h)) (fun h => Or.inl (unequal h)))
  exact ⟨hmeagre, hdense, equal⟩

end Muskat

#print axioms Muskat.pressure_criterion
#print axioms Muskat.obtuse_corner_smooths
#print axioms Muskat.exact_initial_data_release_time
#print axioms Muskat.pressure_coordinate_exists
#print axioms Muskat.pressure_amplification_up_to_release
#print axioms Muskat.tangent_rigidity_and_last_contact_angle
#print axioms Muskat.exclusion_of_persistent_two_fluid_corners
