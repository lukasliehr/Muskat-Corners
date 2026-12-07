module

public import Muskat.Two.SelectorMoment

@[expose] public section

/-! Detecting the departure of a center with two fixed smooth height moments. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def selectorNorm (η : ℝ → ℝ) : ℝ := ∫ x, |η x|

theorem selectorNorm_nonneg (η : ℝ → ℝ) : 0 ≤ selectorNorm η := integral_nonneg (fun _ => abs_nonneg _)

theorem FlankFits.wedge_error {g : ℝ → ℝ} {a L ε ρ p q : ℝ}
    (h : FlankFits g a L ε ρ p q) {u : ℝ} (hu : |u| ≤ ρ) :
    |g (a+u)-g a-wedge p q u| ≤ ε*|u| := by
  rcases lt_trichotomy u 0 with hn | rfl | hp
  · have H := (h.2.2 (-u) ⟨neg_pos.mpr hn,by rwa [abs_of_neg hn] at hu⟩).1
    rw [sub_neg_eq_add] at H
    rw [wedge,if_pos hn,abs_of_neg hn,←abs_neg]
    convert H using 2; ring
  · simp [wedge]
  · simpa only [wedge,if_neg hp.not_gt,abs_of_pos hp] using
      (h.2.2 u ⟨hp,(abs_of_pos hp) ▸ hu⟩).2

theorem selectorHeight_affine_bound {η g : ℝ → ℝ} (hη : IsTestOn univ η)
    (hann : ∀ a b : ℝ, (∫ y, η y*(a+b*y)) = 0) (hg : Continuous g) {x r E : ℝ} (hr : 0 < r)
    (A B : ℝ) (fit : ∀ y ∈ tsupport η, |g (x+r*y)-(A+B*y)| ≤ E) :
    |selectorHeight η g x r| ≤ r*E*selectorNorm η := by
  have H := selectorPair_error hη (hF := hg.comp (continuous_const.add (continuous_const.mul continuous_id)))
    (hG := continuous_const.add (continuous_const.mul continuous_id)) fit
  change |(∫ y, η y*g (x+r*y)) - (∫ y, η y*(A+B*y))| ≤ _ at H
  rw [hann,sub_zero] at H
  rw [selectorHeight,abs_mul,abs_of_pos hr,mul_assoc]
  exact mul_le_mul_of_nonneg_left H hr.le

/-- While the moving tip remains in the tracking band, the entire right test
is supported on the right affine flank. -/
theorem flank_moment_small {g : ℝ → ℝ} (hg : Continuous g) {a x L ε ρ p q r : ℝ}
    (hfit : FlankFits g a L ε ρ p q) (hε : 0 ≤ ε) (hr : 0 < r) (hR : 3*r ≤ ρ)
    (hd : |x-a| ≤ r/4) : |selectorHeight flankTest g x r| ≤ (3*selectorNorm flankTest)*ε*r^2 := by
  apply le_trans (selectorHeight_affine_bound (testOn_mono flankTest_spec (subset_univ _))
    (selectorTest_affine (bump_univ flankBump)) hg hr (E := ε*(3*r)) (g a+q*(x-a)) (q*r) ?_) (le_of_eq (by ring))
  intro y hy
  let d := x-a+r*y
  have h := flankTest_spec.2.2 hy
  have hdpos : 0<d := by dsimp [d]; nlinarith [(abs_le.mp hd).1,mul_lt_mul_of_pos_left h.1 hr]
  have hds : d ≤ 3*r := by dsimp [d]; nlinarith [(abs_le.mp hd).2,mul_lt_mul_of_pos_left h.2 hr]
  have H := (hfit.2.2 d ⟨hdpos,hds.trans hR⟩).2
  rw [show a+d=x+r*y by dsimp [d]; ring] at H
  have heq : g (x+r*y) - (g a + q*(x-a) + q*r*y) = g (x+r*y) - g a - q*d := by dsimp [d]; ring
  rw [heq]; exact H.trans (mul_le_mul_of_nonneg_left hds hε)

/-- The vertex test at its initial center sees the slope jump up to O(εr²). -/
theorem initial_vertex_moment {g : ℝ → ℝ} (hg : Continuous g) {x L ε ρ p q r : ℝ}
    (hfit : FlankFits g x L ε ρ p q) (hε : 0 ≤ ε) (hr : 0 < r) (hR : r ≤ ρ) :
    |selectorHeight vertexTest g x r - (q-p)*r^2| ≤ selectorNorm vertexTest*ε*r^2 := by
  let η := vertexTest
  have hη := testOn_mono vertexTest_spec (subset_univ _)
  let F (y : ℝ) := g (x+r*y)
  let W (y : ℝ) := g x + r*wedge p q y
  have hF : Continuous F := hg.comp (continuous_const.add (continuous_const.mul continuous_id))
  have hW : Continuous W := continuous_const.add (continuous_const.mul (wedge_continuous p q))
  have hPair := selectorPair_error (η := η) hη hF hW (E := ε*r) (by
    intro y hy
    have hh := vertexTest_spec.2.2 hy
    have hys : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
    have hsr : |r*y| ≤ r := by rw [abs_mul,abs_of_pos hr]; exact mul_le_of_le_one_right hr.le hys
    have H := hfit.wedge_error (hsr.trans hR)
    rw [wedge_scale p q y hr] at H
    change |g (x+r*y)-(g x+r*wedge p q y)| ≤ ε*r
    simpa only [←sub_sub] using H.trans (mul_le_mul_of_nonneg_left hsr hε))
  have hzero : (∫ y, η y) = 0 := (integral_test_affine (deriv_test (bump_univ vertexBump))).1
  have hi : Integrable η := hη.1.continuous.integrable_of_hasCompactSupport hη.2.1
  have hWint : Integrable (fun y => η y*wedge p q y) := (hη.1.continuous.mul (wedge_continuous ..)).integrable_of_hasCompactSupport hη.2.1.mul_right
  have he (y : ℝ) : η y*W y = η y*g x + r*(η y*wedge p q y) := by dsimp [W]; ring
  simp only [he,integral_add (hi.mul_const _) (hWint.const_mul r),integral_mul_const,integral_const_mul,
    hzero,zero_mul,zero_add] at hPair
  rw [show (∫ y, η y*wedge p q y) = q-p from vertexTest_wedge p q] at hPair
  change |selectorPair η g x r-r*(q-p)| ≤ ε*r*selectorNorm η at hPair
  change |r*selectorPair η g x r - (q-p)*r^2| ≤ _
  rw [show r*selectorPair η g x r-(q-p)*r^2=r*(selectorPair η g x r-r*(q-p)) by ring,abs_mul,abs_of_pos hr]
  exact (mul_le_mul_of_nonneg_left hPair hr.le).trans_eq (by ring)

/-- At the first exit, the entire vertex test is on one affine flank of the new center. -/
theorem exit_vertex_moment {g : ℝ → ℝ} (hg : Continuous g) {a x L ε ρ p q r : ℝ}
    (hfit : FlankFits g a L ε ρ p q) (hε : 0 ≤ ε) (hr : 0 < r) (hR : 2*r ≤ ρ)
    (hex : |x-a| = r) : |selectorHeight vertexTest g x r| ≤ (2*selectorNorm vertexTest)*ε*r^2 := by
  let m := if x < a then p else q
  apply le_trans (selectorHeight_affine_bound (testOn_mono vertexTest_spec (subset_univ _))
    (selectorTest_affine (bump_univ vertexBump)) hg hr (E := ε*(2*r)) (g a+m*(x-a)) (m*r) ?_) (le_of_eq (by ring))
  intro y hy
  let d := x-a+r*y
  have hh := vertexTest_spec.2.2 hy
  have hyr : |r*y| ≤ r/2 := by rw [abs_mul,abs_of_pos hr]; nlinarith [mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hh.1.le,hh.2.le⟩) hr.le]
  have hd : |d| ≤ 2*r := (abs_add_le ..).trans (by rw [hex]; linarith)
  have he : wedge p q d = m*d := by
    by_cases h : x < a
    · have hxa := (abs_of_neg (sub_neg.mpr h)).symm.trans hex
      simp only [m,if_pos h,wedge,ite_eq_left_iff]
      exact fun he => False.elim (he (by dsimp [d]; linarith [(abs_le.mp hyr).2]))
    · have hxa := (abs_of_nonneg (sub_nonneg.mpr (le_of_not_gt h))).symm.trans hex
      simp [m,h,wedge,show ¬d<0 by dsimp [d]; linarith [(abs_le.mp hyr).1]]
  have H := hfit.wedge_error (hd.trans hR)
  rw [he,show a+d=x+r*y by dsimp [d]; ring] at H
  have heq : g (x+r*y) - (g a + m*(x-a) + m*r*y) = g (x+r*y) - g a - m*d := by dsimp [d]; ring
  rw [heq]; exact H.trans (mul_le_mul_of_nonneg_left hd hε)

end Muskat.Two
