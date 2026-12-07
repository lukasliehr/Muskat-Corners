module

public import Muskat.Analysis.Submean
public import Muskat.One.Spatial

import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # Quadratic growth from contact and the local pressure-growth obstruction -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Real Complex
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- At the center of a disk the submean inequality for the complementary Laplacian
bounds the circle average of a nonnegative Poisson solution. -/
theorem circleAverage_le_quadratic {u : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A) (cu : Continuous u)
    (hu : WeakLap univ u (A.indicator fun _ => 1)) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    circleAverage u c R ≤ u c + R ^ 2 := by
  let q (z : ℂ) := (c.re-z.re)^2
  have cq : ContDiff ℝ 2 q := (contDiff_const.sub Complex.reCLM.contDiff).pow 2
  have hq : WeakLap univ q (fun _ => 2) := by
    have H := weakLap_of_contDiffAt (U := univ) MeasurableSet.univ (fun _ _ => cq.contDiffAt)
    have he : Δ q = (fun _ : ℂ => (2 : ℝ)) := by
      funext y
      exact (laplacian_const_sub_comp (k := fun z : ℂ => z.re^2) (Complex.reCLM.contDiff.pow 2) c y).trans
        (laplacian_re_sq _)
    rwa [he] at H
  have hd := hq.sub hu cq.continuous.locallyIntegrable cu.locallyIntegrable continuous_const.locallyIntegrable
    (continuous_const.locallyIntegrable.indicator hA)
  have hs : WeakSubharmonic univ (q-u) := by
    apply hd.subharmonic
    filter_upwards with z
    by_cases hz : z ∈ A <;> simp [hz]
  have hh := weak_circle_submean (cq.continuous.sub cu).continuousOn hs hR (subset_univ (closedBall c R))
  rw [circleAverage_sub cq.continuous.continuousOn.circleIntegrable' cu.continuousOn.circleIntegrable'] at hh
  change (c.re-c.re)^2 - u c ≤ _ at hh
  have hh' : circleAverage q c R ≤ R ^ 2 := by
    apply circleAverage_mono_on_of_le_circle cq.continuous.continuousOn.circleIntegrable'
    intro z hz
    have h := (c-z).abs_re_le_norm
    rw [Complex.sub_re, ← dist_eq_norm, dist_comm c z, mem_sphere.mp hz, abs_of_pos hR] at h
    exact (sq_le_sq.mpr (by simpa [abs_of_pos hR] using h))
  linarith

/-- On the concentric half-disk the Poisson extension of nonnegative data is at
most four times its boundary average. -/
theorem poissonIntegral_le_four_average {c z : ℂ} {R : ℝ} (hR : 0 < R) (hz : dist z c ≤ R / 2)
    {u : ℂ → ℝ} (cu : Continuous u) (hn : ∀ x, 0 ≤ u x) :
    poissonIntegral c R u z ≤ 4 * circleAverage u c R := by
  have hzB : z ∈ ball c R := mem_ball.mpr (by linarith)
  have he : 4 * circleAverage u c R = circleAverage (fun w => (4 : ℝ) • u w) c R :=
    (circleAverage_fun_smul (a := (4 : ℝ))).symm
  rw [he]
  apply circleAverage_mono (((continuousOn_poissonKernel hzB).mul cu.continuousOn).circleIntegrable hR.le)
    ((cu.const_smul (4 : ℝ)).continuousOn.circleIntegrable')
  intro x hx
  rw [abs_of_pos hR] at hx
  apply mul_le_mul_of_nonneg_right _ (hn x)
  unfold poissonKernel
  have heq : x - c - (z - c) = x-z := by abel
  rw [heq, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hx]
  have hl := dist_triangle x z c
  rw [mem_sphere.mp hx] at hl
  have hD : 0 < dist x z := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
  have hrad : R ≤ 2 * dist x z := by linarith
  nlinarith [sq_le_sq₀ hR.le (by positivity : 0 ≤ 2 * dist x z) |>.mpr hrad, sq_nonneg (dist z c)]

/-- Global quadratic growth from a zero of a nonnegative obstacle potential, also
applicable to every restarted increment. -/
theorem quadratic_growth {u : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A) (cu : Continuous u)
    (hn : ∀ w, 0 ≤ u w) (hu : WeakLap univ u (A.indicator fun _ => 1))
    (c z : ℂ) : u z ≤ 4*u c + 16 * (dist z c)^2 := by
  by_cases hz : z = c
  · simp [hz]; linarith [hn c]
  let R := 2 * dist z c
  have hd := dist_pos.mpr hz
  have hR : 0 < R := by dsimp [R]; positivity
  have hzB : z ∈ ball c R := mem_ball.mpr (by dsimp [R]; linarith)
  have hs := hu.subharmonic (Eventually.of_forall (fun x => by by_cases hx : x ∈ A <;> simp [hx]))
  have hcomp := boundedHarmonicComparison_of_weakSubharmonic cu.continuousOn hs
  have harm := poissonExtension_harmonic (c := c) hR cu.continuousOn
  have hcont := continuousOn_poissonExtension (c := c) hR cu.continuousOn
  have major := hcomp _ isOpen_ball isBounded_ball (subset_univ _) _
    (closure_ball c hR.ne' ▸ hcont) harm (fun w hw =>
      (poissonExtension_eqOn (c := c) (R := R) u (frontier_ball_subset_sphere hw)).ge) z hzB
  rw [poissonExtension, if_pos hzB] at major
  have H := poissonIntegral_le_four_average hR (by dsimp [R]; linarith : dist z c ≤ R/2) cu hn
  have hav := circleAverage_le_quadratic hA cu hu c hR
  dsimp [R] at H hav major
  linarith

theorem quadratic_growth_at_zero {u : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A) (cu : Continuous u)
    (hn : ∀ w, 0 ≤ u w) (hu : WeakLap univ u (A.indicator fun _ => 1))
    {c : ℂ} (hc : u c = 0) (z : ℂ) : u z ≤ 16 * (dist z c)^2 := by
  simpa [hc] using quadratic_growth hA cu hn hu c z

/-- Contact at a later time forces the current pressure to have at most quadratic
growth at the point, in every direction. -/
theorem pressure_quadratic_at_contact (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t)
    {c : ℂ} (hc : c ∉ below (S.f t)) (z : ℂ) :
    (t-s) * S.p s z ≤ 16 * (dist z c)^2 := by
  have ht := hs.trans_lt hst
  have hχ := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure s hs)).measurableSet
  have hwt := le_antisymm (le_of_not_gt fun h => hc ((witness_pos_iff S ht c).mp h)) (witness_nonneg S t c)
  have hws := le_antisymm ((witness_mono S hs hst.le c).trans hwt.le) (witness_nonneg S s c)
  have he : (witness S t - witness S s) c = 0 := by simp [hwt,hws]
  exact (pressure_increment_bounds S hs hst z).1.trans (quadratic_growth_at_zero hχ
    ((witness_continuous S t).sub (witness_continuous S s))
    (fun w => sub_nonneg.mpr (witness_mono S hs hst.le w)) (increment_weakLap S hs hst.le) he z)

end Muskat.Proof
