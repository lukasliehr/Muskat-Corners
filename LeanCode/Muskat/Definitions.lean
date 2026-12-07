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

/-- The opening angle ω = π + arctan m_R − arctan m_L, measured inside the lower fluid. -/
def opening (mL mR : ℝ) : ℝ := Real.pi + Real.arctan mR - Real.arctan mL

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

/-- The holomorphic bijection F from the lower half-plane onto D₀, normalized
by its boundary value at 0 and by p₀(F(z)) = −Im z. -/
def IsPressureCoordinate (S : OneFluid) (x₀ : ℝ) (F : ℂ → ℂ) : Prop :=
  let halfPlane : Set ℂ := {z | z.im < 0}
  DifferentiableOn ℂ F halfPlane ∧ BijOn F halfPlane (below (S.f 0)) ∧
  F 0 = apex (S.f 0) x₀ ∧ ContinuousWithinAt F halfPlane 0 ∧
  ∀ z ∈ halfPlane, S.p 0 (F z) = -z.im

/-- The pressure ray X(y) = F(−iy), on which p₀(X(y)) = y. -/
def pressureRay (F : ℂ → ℂ) (y : ℝ) : ℂ := F (-(y : ℂ) * Complex.I)

/-- Λ(t) = sup over y > 0 of v(t, X(y))/y. -/
def loadFactor (S : OneFluid) (F : ℂ → ℂ) (t : ℝ) : ℝ≥0∞ :=
  ⨆ (y : ℝ) (_ : 0 < y), ENNReal.ofReal (potential S.p t (pressureRay F y) / y)

/-- One-sided convergence of actual spatial derivatives, uniformly for the times in J.
The filter is the approach to x₀ along the specified flank. -/
def SlopesApproach (f : ℝ → ℝ → ℝ) (J : Set ℝ) (side : Filter ℝ) (m : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ x in side, ∀ s ∈ J,
    ∃ d : ℝ, HasDerivAt (f s) d x ∧ |d - m| < ε

/-- Direction of the interior bisector, measured from the positive horizontal axis. -/
def bisector (mL mR : ℝ) : ℝ := Real.arctan mR - opening mL mR / 2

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

end Muskat
