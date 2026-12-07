module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! # Maximum principles in bounded sets and below a line -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace Real
open scoped Topology ComplexConjugate

namespace Muskat.Proof

/-- The strictly positive correction to the circle average of the squared norm. -/
theorem circleAverage_normSq (x : ℂ) (r : ℝ) :
    circleAverage Complex.normSq x r = Complex.normSq x + r ^ 2 := by
  let a : ℂ → ℝ := fun z => ((2 : ℂ) * z * conj x).re + (r ^ 2 - Complex.normSq x)
  have ha : HarmonicOnNhd a univ := fun z _ =>
    ((show AnalyticAt ℂ (fun w : ℂ => 2 * w * conj x) z by fun_prop).harmonicAt_re).add
      (harmonicAt_const _)
  have he : EqOn Complex.normSq a (sphere x |r|) := by
    intro z hz
    have hs : Complex.normSq (z - x) = r ^ 2 := by
      rw [Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hz, sq_abs]
    rw [Complex.normSq_sub] at hs
    change _ = (2 * z * conj x).re + _
    rw [mul_assoc, two_mul, Complex.add_re]
    linarith
  rw [circleAverage_congr_sphere he, HarmonicOnNhd.circleAverage_eq (ha.mono (subset_univ _))]
  simp [a, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- On a bounded open set a continuous function satisfying the submean inequality
on interior circles is bounded by its frontier values. -/
theorem bounded_maximum_of_submean {V : Set ℂ} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    {u : ℂ → ℝ} (hc : ContinuousOn u (closure V))
    (hm : ∀ x ∈ V, ∀ r > 0, closedBall x r ⊆ V → u x ≤ circleAverage u x r)
    (hf : ∀ x ∈ frontier V, u x ≤ 0) : ∀ z ∈ V, u z ≤ 0 := by
  intro z hz
  by_contra! hpos
  have hk : IsCompact (closure V) := hb.isCompact_closure
  have hn : (closure V).Nonempty := ⟨z, subset_closure hz⟩
  obtain ⟨y, _, hy⟩ := hk.exists_isMaxOn hn Complex.continuous_normSq.continuousOn
  let δ := u z / (2 * (Complex.normSq y + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity [Complex.normSq_nonneg y]
  have hδy : δ * Complex.normSq y < u z := by
    have hy' := Complex.normSq_nonneg y
    dsimp [δ]
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_nonneg hpos.le hy']
  let F : ℂ → ℝ := fun w => u w + δ * Complex.normSq w
  have hcF : ContinuousOn F (closure V) :=
    hc.add (continuous_const.mul Complex.continuous_normSq).continuousOn
  obtain ⟨x, hx, hmax⟩ := hk.exists_isMaxOn hn hcF
  have hxV : x ∈ V := by
    by_contra hx'
    have hfx := hf x (hV.frontier_eq ▸ ⟨hx, hx'⟩)
    have hnorm := mul_le_mul_of_nonneg_left (hy hx) hδ.le
    have hmx := hmax (subset_closure hz)
    change u z + δ * Complex.normSq z ≤ u x + δ * Complex.normSq x at hmx
    linarith [mul_nonneg hδ.le (Complex.normSq_nonneg z)]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hV.mem_nhds hxV)
  have hs : sphere x |r| ⊆ closure V := by
    rw [abs_of_pos hr]
    exact sphere_subset_closedBall.trans (hball.trans subset_closure)
  have hF := circleAverage_mono_on_of_le_circle (hcF.mono hs).circleIntegrable'
    (fun w hw => hmax (hs hw))
  have he : circleAverage F x r = circleAverage u x r + δ * (Complex.normSq x + r ^ 2) := by
    unfold F
    rw [circleAverage_fun_add (f₂ := fun w => δ * Complex.normSq w) (hc.mono hs).circleIntegrable'
      ((continuous_const.mul Complex.continuous_normSq).continuousOn.mono hs).circleIntegrable']
    change _ + circleAverage (fun w => δ • Complex.normSq w) x r = _
    rw [circleAverage_fun_smul, circleAverage_normSq, smul_eq_mul]
  rw [he] at hF
  change _ ≤ u x + δ * Complex.normSq x at hF
  nlinarith [hm x hxV r hr hball, mul_pos hδ (sq_pos_of_pos hr)]

/-- Harmonic comparison on every bounded open subset of `U`. -/
def BoundedHarmonicComparison (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ V : Set ℂ, IsOpen V → Bornology.IsBounded V → V ⊆ U →
    ∀ h : ℂ → ℝ, ContinuousOn h (closure V) → HarmonicOnNhd h V →
      (∀ z ∈ frontier V, u z ≤ h z) → ∀ z ∈ V, u z ≤ h z

theorem boundedHarmonicComparison_of_harmonic {u : ℂ → ℝ} {U : Set ℂ}
    (hc : ContinuousOn u (closure U)) (hu : HarmonicOnNhd u U) :
    BoundedHarmonicComparison u U := by
  intro V hV hb hs h hh hhar hbdy x hx
  have hdiff := (hu.mono hs).sub hhar
  apply sub_nonpos.mp
  apply bounded_maximum_of_submean hV hb ((hc.mono (closure_mono hs)).sub hh) _
    (fun z hz => sub_nonpos.mpr (hbdy z hz)) x hx
  intro z hz r hr hB
  apply le_of_eq
  apply Eq.symm
  exact HarmonicOnNhd.circleAverage_eq (hdiff.mono (by simpa [abs_of_pos hr] using hB))

/-- The logarithmic barrier above the half-plane reduces an unbounded problem to
bounded-domain comparison. Only the finite frontier and an upper bound enter. -/
theorem halfplane_of_bounded_comparison {U : Set ℂ} {u : ℂ → ℝ} {Y M : ℝ}
    (hU : IsOpen U) (hY : ∀ z ∈ U, z.im ≤ Y) (hM : ∀ z ∈ closure U, u z ≤ M)
    (hb : ∀ z ∈ frontier U, u z ≤ 0) (hcomp : BoundedHarmonicComparison u U) :
    ∀ x ∈ U, u x ≤ 0 := by
  intro x hx
  let p : ℂ := ⟨0, Y + 1⟩
  have hline : closure U ⊆ {z : ℂ | z.im ≤ Y} :=
    (isClosed_le Complex.continuous_im continuous_const).closure_subset_iff.mpr hY
  have hd : ∀ z ∈ closure U, 1 ≤ ‖z - p‖ := by
    intro z hz
    have hl := hline hz
    change z.im ≤ Y at hl
    have ha := neg_abs_le (z - p).im
    have hb' := Complex.abs_im_le_norm (z - p)
    rw [Complex.sub_im] at ha
    change -|(z.im - (Y + 1))| ≤ z.im - (Y + 1) at ha
    change |z.im - (Y + 1)| ≤ ‖z - p‖ at hb'
    linarith
  by_contra! hpos
  let L : ℂ → ℝ := fun z => Real.log ‖z - p‖
  have hL : ∀ z ∈ closure U, 0 ≤ L z := fun z hz => Real.log_nonneg (hd z hz)
  let ε := u x / (L x + 1)
  have hε : 0 < ε := div_pos hpos (by linarith [hL x (subset_closure hx)])
  have hεx : ε * L x < u x := by
    have he : ε * (L x + 1) = u x := div_mul_cancel₀ _ (by linarith [hL x (subset_closure hx)])
    linarith
  let R := max (dist x p + 1) (Real.exp (M / ε))
  let V := U ∩ ball p R
  have hxV : x ∈ V := ⟨hx, mem_ball.mpr ((lt_add_one (dist x p)).trans_le (le_max_left _ _))⟩
  have hsub : closure V ⊆ closure U := closure_mono inter_subset_left
  have hne : ∀ z ∈ closure U, z - p ≠ 0 := by
    intro z hz heq
    have := hd z hz
    norm_num [heq] at this
  have hcont : ContinuousOn (fun z => ε * L z) (closure V) := by
    apply continuousOn_const.mul
    exact (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.log
      (fun z hz => norm_ne_zero_iff.mpr (hne z (hsub hz)))
  have hhar : HarmonicOnNhd (fun z => ε * L z) V := by
    intro z hz
    exact (AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z - p)
      (by fun_prop) (hne z (hsub (subset_closure hz)))).const_smul (c := ε)
  refine hεx.not_ge (hcomp V (hU.inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
    inter_subset_left _ hcont hhar ?_ x hxV)
  intro z hz
  rcases frontier_inter_subset U (ball p R) hz with hh | hh
  · exact (hb z hh.1).trans (mul_nonneg hε.le (hL _ (frontier_subset_closure hh.1)))
  · have hs : dist z p = R := mem_sphere.mp (frontier_ball_subset_sphere hh.2)
    have hh' : Real.exp (M / ε) ≤ ‖z - p‖ := by
      rw [← dist_eq_norm, hs]
      exact le_max_right _ _
    have hlog := (Real.le_log_iff_exp_le (lt_of_lt_of_le zero_lt_one (hd z hh.1))).2 hh'
    exact (hM z hh.1).trans (by simpa [mul_comm] using (div_le_iff₀ hε).mp hlog)

/-- The bounded-above maximum principle for a classical harmonic function below a line. -/
theorem halfplane_harmonic_nonpos {U : Set ℂ} {u : ℂ → ℝ} {Y M : ℝ}
    (hU : IsOpen U) (hY : ∀ z ∈ U, z.im ≤ Y) (hM : ∀ z ∈ U, u z ≤ M)
    (hc : ContinuousOn u (closure U)) (hh : HarmonicOnNhd u U)
    (hb : ∀ z ∈ frontier U, u z ≤ 0) : ∀ x ∈ U, u x ≤ 0 := by
  apply halfplane_of_bounded_comparison hU hY (M := max 0 M) _ hb
    (boundedHarmonicComparison_of_harmonic hc hh)
  intro z hz
  by_cases hi : z ∈ U
  · exact (hM z hi).trans (le_max_right _ _)
  · exact (hb z (hU.frontier_eq ▸ ⟨hz, hi⟩)).trans (le_max_left _ _)

end Muskat.Proof
