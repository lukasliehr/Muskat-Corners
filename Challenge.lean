module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.CompletePartialOrder

@[expose] public section

/-!
# Waiting and smoothing of Muskat corners

The statement numbers and the notation follow `Results/results.pdf`. We identify the Euclidean plane
with `ℂ`, so `z.re` and `z.im` are the horizontal and vertical coordinates.
Time is real. For one fluid, all evolution conditions concern times `t ≥ 0`. The proofs are in
`Solution.lean`.

## Statements

* Definition 1.1 is `OneFluid`.
* Theorem 1.1 is `pressure_criterion`.
* Corollary 1.2 is `obtuse_corner_smooths`.
* Theorem 1.3 is `exact_initial_data_release_time`.
* Lemma 1.4 is `pressure_coordinate_exists`.
* Theorem 1.5 is `pressure_amplification_up_to_release`.
* Theorem 1.6 is `tangent_rigidity_and_last_contact_angle`.
* Definition 2.1 is `TwoFluid`.
* Theorem 2.2 is `exclusion_of_persistent_two_fluid_corners`.

The one-fluid statements concern a flow `S : OneFluid`, and the two-fluid statement concerns
a flow `S : TwoFluid (Icc a b)`. The fields of these two structures are the conditions of
Definitions 1.1 and 2.1.

## Notation

* `Icc a b`, `Ico a b`, `Ioc a b`, `Ioo a b` and `Ici a` are [a,b], [a,b), (a,b], (a,b)
  and [a,∞).
* `sInf A` is the infimum of the set `A`, `f '' A` is the image of `A` under `f`, and `Aᶜ`
  is the complement of `A`.
* `Tendsto f (𝓝[<] T) (𝓝 L)` means that f(t) → L as t ↑ T. The filter `𝓝[>] T` is the
  approach to T from the right.
* `∀ᶠ x in 𝓝[<] x₀, P x` means that P(x) holds for all x < x₀ sufficiently close to x₀.
* `ℝ≥0∞` is [0,∞] and `⊤` is +∞. The integral `∫⁻` takes values in [0,∞]. Further,
  `ENNReal.ofReal x` is max(x,0) as an element of [0,∞], and `.toReal` maps a finite
  element of [0,∞] to the same real number.
* `deriv g` is g′, `HasDerivAt g d x` means that g′(x) = d, `fderiv ℝ φ z e` is the
  derivative of φ at z in the direction e, `Δ φ` is the Laplacian of φ, and `inner ℝ u e`
  is u · e.
* `let x := e` abbreviates `e` by `x` in the remainder of a statement.
-/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ENNReal NNReal ContDiff Laplacian

namespace Muskat

/-- Smooth test functions with compact support contained in the indicated open set. -/
def IsTestOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (U : Set E) (φ : E → ℝ) : Prop :=
  ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ U

/-- The distributional equation Δw = 𝟙_A in U, tested against smooth functions. -/
def HasIndicatorLaplacian (w : ℂ → ℝ) (A U : Set ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, IsTestOn U φ →
    (∫ z in U, w z * (Δ φ) z) = ∫ z in U ∩ A, φ z

/-! ## One fluid in the falling frame -/

/-- The open region {(x,Y) : Y < g(x)} below the graph of g. -/
def below (g : ℝ → ℝ) : Set ℂ := {z | z.im < g z.re}

/-- The point (x₀, g(x₀)) of the graph of g. -/
def apex (g : ℝ → ℝ) (x₀ : ℝ) : ℂ := ⟨x₀, g x₀⟩

/-- Normalized pressure in a subgraph, extended by zero to the entire plane. -/
def IsPressure (p : ℂ → ℝ) (D : Set ℂ) : Prop :=
  Continuous p ∧ HarmonicOnNhd p D ∧ (∀ z ∈ D, 0 < p z) ∧
  (∀ z ∉ D, p z = 0) ∧ ∃ M : ℝ, ∀ z ∈ D, |p z + z.im| ≤ M

/-- Time integral of the zero-extended pressure. -/
def potential (p : ℝ → ℂ → ℝ) (t : ℝ) (z : ℂ) : ℝ := ∫ s in 0..t, p s z

/-- Potential of the flat solution with initial height zero. -/
def flatPotential (t Y : ℝ) : ℝ := ∫ s in 0..t, max 0 (s - Y)

/-- Condition (3) of Definition 1.1 at time t. The datum is g₀ and
the current graph is g. The flat bounds fix the normalization at depth. -/
def IsObstaclePotential (g₀ g : ℝ → ℝ) (t : ℝ) (w : ℂ → ℝ) : Prop :=
  ContDiff ℝ 1 w ∧ (∀ z, 0 ≤ w z) ∧ {z | 0 < w z} = below g ∧
  HasIndicatorLaplacian w (below g \ below g₀) univ ∧
  ∀ H : ℝ, (∀ x, |g₀ x| ≤ H) → ∀ z : ℂ,
    flatPotential t (z.im + H) ≤ w z ∧ w z ≤ flatPotential t (z.im - H)

/-- Definition 1.1. A one-fluid flow, which describes the Alazard–Koch graph evolution with
its normalized pressure. The field `f t x` is the height f(t,x) = h(t,x) + t in the falling
frame, where h is the physical height, and `p t` is the pressure at time t. The initial
datum is f 0. For each positive time the obstacle potential selects the graph, and the
proofs identify this potential with the time integral `potential p t`. -/
structure OneFluid where
  f : ℝ → ℝ → ℝ
  p : ℝ → ℂ → ℝ
  bounded : ∃ H : ℝ, ∀ x, |f 0 x| ≤ H
  lipschitz : ∃ L : ℝ≥0, LipschitzWith L (f 0)
  evolution : ∀ t > 0, ∃ w, IsObstaclePotential (f 0) (f t) t w
  pressure : ∀ t ≥ 0, IsPressure (p t) (below (f t))

/-- Smoothness on both punctured flanks and the two finite derivative limits.
The pressure criterion also includes the regular case mL = mR. -/
def InitialSides (g : ℝ → ℝ) (x₀ mL mR : ℝ) : Prop :=
  (∃ δ > 0, ContDiffOn ℝ ∞ g (Ioo (x₀ - δ) x₀ ∪ Ioo x₀ (x₀ + δ))) ∧
  Tendsto (deriv g) (𝓝[<] x₀) (𝓝 mL) ∧ Tendsto (deriv g) (𝓝[>] x₀) (𝓝 mR)

/-- First release time. For a bounded datum the release set is nonempty by flat comparison. -/
def OneFluid.releaseTime (S : OneFluid) (x₀ : ℝ) : ℝ :=
  sInf {t | 0 < t ∧ S.f 0 x₀ < S.f t x₀}

/-- Vertical interior sample Aᵣ = c − r eᵧ. -/
def sample (c : ℂ) (r : ℝ) : ℂ := c - (r : ℂ) * Complex.I

/-- 𝓟ₜ(R) = ∫₀ᴿ pₜ(Aᵣ) dr/r³, as a nonnegative integral allowing +∞. -/
def accumulation (p : ℂ → ℝ) (c : ℂ) (R : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioo 0 R, ENNReal.ofReal (p (sample c r) / r ^ 3)

/-- Theorem 1.1. The pressure criterion. Let f₀ = f(0,·) be smooth on both sides of x₀ with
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
  sorry

/-- The opening angle ω = π + arctan m_R − arctan m_L, measured inside the lower fluid. -/
def opening (mL mR : ℝ) : ℝ := Real.pi + Real.arctan mR - Real.arctan mL

/-- Corollary 1.2. If ω > π/2, then the second alternative of Theorem 1.1 holds.
In particular, T > 0 implies ω ≤ π/2. -/
theorem obtuse_corner_smooths (S : OneFluid) {x₀ mL mR : ℝ}
    (hsides : InitialSides (S.f 0) x₀ mL mR) (hω : Real.pi / 2 < opening mL mR) :
    S.releaseTime x₀ = 0 ∧ ∃ a b : ℝ, x₀ ∈ Ioo a b ∧
      ∀ t > 0, AnalyticOnNhd ℝ (S.f t) (Ioo a b) := by
  sorry

/-- A C² boundary has a local C² defining function with nonzero differential. -/
def HasC2Boundary (Ω : Set ℂ) : Prop :=
  ∀ z ∈ frontier Ω, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧ ∃ ρ : ℂ → ℝ,
    ContDiffOn ℝ 2 ρ U ∧ ρ z = 0 ∧ fderiv ℝ ρ z ≠ 0 ∧
    Ω ∩ U = {w ∈ U | ρ w < 0}

/-- A test region Σ, which is a bounded connected open set with C² boundary that contains c,
together with the solutions q and a of the two Dirichlet problems

  −Δq = 𝟙_{Σ∖D} in Σ, q = 0 on ∂Σ,   and   Δa = 0 in Σ, a = p₀ on ∂Σ.

At the tip, Q(Σ) = q(c) and P(Σ) = a(c). The equation for q is distributional. -/
structure ReleaseTest (D : Set ℂ) (p₀ : ℂ → ℝ) (c : ℂ) where
  domain : Set ℂ
  isOpen : IsOpen domain
  bounded : Bornology.IsBounded domain
  connected : IsConnected domain
  boundary : HasC2Boundary domain
  tip : c ∈ domain
  q : ℂ → ℝ
  a : ℂ → ℝ
  q_cont : ContinuousOn q (closure domain)
  q_poisson : HasIndicatorLaplacian (fun z => -q z) (domain \ D) domain
  q_boundary : ∀ z ∈ frontier domain, q z = 0
  a_cont : ContinuousOn a (closure domain)
  a_harmonic : HarmonicOnNhd a domain
  a_boundary : ∀ z ∈ frontier domain, a z = p₀ z

/-- Theorem 1.3. Exact initial-data release time. For every x₀ ∈ ℝ, the release time T at
c = (x₀, f₀(x₀)) satisfies T = inf Q(Σ)/P(Σ), where the infimum is taken over all test
regions Σ with P(Σ) > 0. -/
theorem exact_initial_data_release_time (S : OneFluid) (x₀ : ℝ) :
    let c := apex (S.f 0) x₀
    S.releaseTime x₀ = sInf {ratio : ℝ |
      ∃ Ω : ReleaseTest (below (S.f 0)) (S.p 0) c, 0 < Ω.a c ∧ ratio = Ω.q c / Ω.a c} := by
  sorry

/-- The holomorphic bijection F from the lower half-plane onto D₀, normalized
by its boundary value at 0 and by p₀(F(z)) = −Im z. -/
def IsPressureCoordinate (S : OneFluid) (x₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  let halfPlane : Set ℂ := {z | z.im < 0}
  DifferentiableOn ℂ F halfPlane ∧ BijOn F halfPlane (below (S.f 0)) ∧
  F 0 = apex (S.f 0) x₀ ∧ ContinuousWithinAt F halfPlane 0 ∧
  ∀ z ∈ halfPlane, S.p 0 (F z) = -z.im

/-- Lemma 1.4. Every point of the initial graph has a pressure coordinate. -/
theorem pressure_coordinate_exists (S : OneFluid) (x₀ : ℝ) :
    ∃ F : ℂ → ℂ, IsPressureCoordinate S x₀ F := by
  sorry

/-- The pressure ray X(y) = F(−iy), on which p₀(X(y)) = y. -/
def pressureRay (F : ℂ → ℂ) (y : ℝ) : ℂ := F (-(y : ℂ) * Complex.I)

/-- Λ(t) = sup over y > 0 of v(t, X(y))/y. -/
def loadFactor (S : OneFluid) (F : ℂ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 < y), ENNReal.ofReal (potential S.p t (pressureRay F y) / y)

/-- Theorem 1.5. Pressure amplification up to release. Let c = (x₀, f₀(x₀)) be a corner,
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
  sorry

/-- One-sided convergence of actual spatial derivatives, uniformly for the times in J.
The filter is the approach to x₀ along the specified flank. -/
def SlopesApproach (f : ℝ → ℝ → ℝ) (J : Set ℝ) (side : Filter ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x in side, ∀ s ∈ J,
    ∃ d : ℝ, HasDerivAt (f s) d x ∧ |d - m| < ε

/-- Direction of the interior bisector, measured from the positive horizontal axis. -/
def bisector (mL mR : ℝ) : ℝ := Real.arctan mR - opening mL mR / 2

/-- Theorem 1.6. Tangent rigidity and the last contact angle. Let c = (x₀, f₀(x₀)) be a
corner, which means m_L ≠ m_R, with release time T > 0.

1. For every 0 ≤ t < T, we have ∂ₓf(s,x) → m_L as x ↑ x₀ and ∂ₓf(s,x) → m_R as x ↓ x₀,
   uniformly in s ∈ [0,t].
2. We have ∂ₓf(T,x) → −1/m_R as x ↑ x₀ and ∂ₓf(T,x) → −1/m_L as x ↓ x₀. These slopes give
   the opening π − ω and the bisector of the initial corner.
3. For every t > T, the function f(t,·) is real analytic at x₀.

Since T > 0, Corollary 1.2 gives ω ≤ π/2 and therefore m_L > 0 > m_R. -/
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
  sorry

/-! ## Two fluids in physical coordinates -/

/-- Value of a phase-dependent constant. The graph itself has zero area. -/
def phaseValue (g : ℝ → ℝ) (lower upper : ℝ) (z : ℂ) : ℝ :=
  if z.im < g z.re then lower else upper

/-- At one time, P is a common H¹_loc pressure and u the Darcy velocity.
Testing in every constant direction e gives the weak identity ∇P = −μu − ρeᵧ.
The last integral expresses zero divergence in the phases and matching normal flux. -/
def IsDarcyField (g : ℝ → ℝ) (μLower μUpper ρLower ρUpper : ℝ)
    (P : ℂ → ℝ) (u : ℂ → ℂ) : Prop :=
  let μ := phaseValue g μLower μUpper
  let ρ := phaseValue g ρLower ρUpper
  (∀ K : Set ℂ, IsCompact K →
    MemLp P 2 (volume.restrict K) ∧ MemLp u 2 (volume.restrict K)) ∧
  ∀ φ : ℂ → ℝ, IsTestOn univ φ →
    (∀ e : ℂ, (∫ z, P z * fderiv ℝ φ z e) =
      ∫ z, (μ z * inner ℝ (u z) e + ρ z * e.im) * φ z) ∧
    (∫ z, fderiv ℝ φ z (u z)) = 0

/-- The lower fluid obeys ∂ₜχ + div(χu) = 0 in spacetime distributions.
The derivative of φ in the direction (1,u) is ∂ₜφ + u · ∇φ. -/
def TransportsLowerFluid (I : Set ℝ) (f : ℝ → ℝ → ℝ) (u : ℝ → ℂ → ℂ) : Prop :=
  ∀ φ : ℝ × ℂ → ℝ, IsTestOn (interior I ×ˢ univ) φ →
    (∫ w in {w : ℝ × ℂ | w.1 ∈ I ∧ w.2 ∈ below (f w.1)},
      fderiv ℝ φ w (1, u w.1 w.2)) = 0

/-- Definition 2.1. A two-fluid flow with subquadratic dissipation growth.
Continuity in time is uniform in x, as in C(I; L∞). The growth exponent is
shared by every time, while the constant in the disk bound may depend on t. -/
structure TwoFluid (I : Set ℝ) where
  f : ℝ → ℝ → ℝ
  u : ℝ → ℂ → ℂ
  μLower : ℝ
  μUpper : ℝ
  ρLower : ℝ
  ρUpper : ℝ
  viscosities : 0 < μLower ∧ 0 < μUpper
  stable : ρUpper < ρLower
  bounded : ∃ H : ℝ, ∀ t ∈ I, ∀ x, |f t x| ≤ H
  lipschitz : ∃ L : ℝ≥0, ∀ t ∈ I, LipschitzWith L (f t)
  timeContinuous : ∀ t ∈ I, TendstoUniformly f (f t) (𝓝[I] t)
  darcy : ∀ t ∈ I, ∃ P : ℂ → ℝ, IsDarcyField (f t) μLower μUpper ρLower ρUpper P (u t)
  integrable : LocallyIntegrableOn (Function.uncurry u) (I ×ˢ univ)
  transport : TransportsLowerFluid I f u
  dissipation : ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ t ∈ I, ∃ C : ℝ, ∀ R ≥ 1,
    (∫ z in Metric.ball 0 R, phaseValue (f t) μLower μUpper z * ‖u t z‖ ^ 2) ≤ C * R ^ (2 * a)

/-- A finite-angle corner has distinct finite left and right secant limits. -/
def IsCorner (g : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ mL mR : ℝ, mL ≠ mR ∧
    Tendsto (fun r => (g x - g (x - r)) / r) (𝓝[>] 0) (𝓝 mL) ∧
    Tendsto (fun r => (g (x + r) - g x) / r) (𝓝[>] 0) (𝓝 mR)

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
  sorry

end Muskat
