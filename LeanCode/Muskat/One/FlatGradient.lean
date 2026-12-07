module

public import Muskat.One.FlatGrowth
public import Muskat.One.Gradient

@[expose] public section

/-! # Polynomially sublinear gradient growth for flat initial data -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The similarity ratio in the coordinates straightening a slope. -/
def flatStretch (s : ℝ) : ℝ := ‖1-(s:ℂ)*Complex.I‖

theorem one_le_flatStretch (s : ℝ) : 1 ≤ flatStretch s := by
  simpa [flatStretch,Complex.mul_re] using Complex.abs_re_le_norm (1-(s:ℂ)*Complex.I)

theorem flatCoordinate_dist (s a : ℝ) (v z : ℂ) :
    dist (flatCoordinate s a v) (flatCoordinate s a z) = flatStretch s * dist v z := by
  rw [dist_eq_norm,dist_eq_norm]
  simp only [flatCoordinate,← mul_sub,sub_sub_sub_cancel_right,norm_mul,flatStretch]

theorem flatCoordinate_horizontal (s a : ℝ) (z : ℂ) : |z.re| ≤ ‖flatCoordinate s a z‖ := by
  have h := (z-(a:ℂ)*Complex.I).abs_re_le_norm
  have H := mul_le_mul_of_nonneg_right (one_le_flatStretch s) (norm_nonneg (z-(a:ℂ)*Complex.I))
  simp only [flatCoordinate,norm_mul]
  simpa [Complex.mul_re,flatStretch] using h.trans (by simpa [flatStretch] using H)

/-- Cubic gap bound in a disk of radius `N³`. -/
theorem flat_gap_disk {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x) :
    ∃ B > 0, ∀ N ≥ (1:ℝ), ∀ x : ℝ, |x| ≤ N^3 → P.current x-P.initial x ≤ B*N^2 := by
  obtain ⟨C,hC,H⟩ := flat_gap_cubic P hi
  let B := 2*C+1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B,hB,fun N hN x hx => ?_⟩
  have hN0 : 0 ≤ N := zero_le_one.trans hN
  have hNs : 1 ≤ N^6 := one_le_pow₀ hN
  have Hx : x^2 ≤ N^6 := by nlinarith [sq_le_sq.mpr (by simpa [abs_of_nonneg (pow_nonneg hN0 3)] using hx : |x| ≤ |N^3|)]
  have hB' : 2*C ≤ B^3 := by dsimp [B]; nlinarith [sq_nonneg C,pow_nonneg hC.le 3]
  have hh : (P.current x-P.initial x)^3 ≤ (B*N^2)^3 := by
    nlinarith [H x, mul_le_mul_of_nonneg_left Hx hC.le, mul_le_mul_of_nonneg_left hNs hC.le, mul_le_mul_of_nonneg_right hB' (pow_nonneg hN0 6)]
  exact (pow_le_pow_iff_left₀ (sub_nonneg.mpr (P.nested x)) (by positivity) (by decide : 3 ≠ 0)).mp hh

/-- Uniform gradient bound of order `N²` on disks of radius `N³`. In the old
fluid one disk derivative estimate improves Harnack's height growth; close to
the old line quadratic free-boundary growth controls the same derivative. -/
theorem flat_gradient_disk {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x) :
    ∃ C > 0, ∀ N ≥ (1:ℝ), ∀ z : ℂ, ‖flatCoordinate s a z‖ ≤ N^3 → ‖fderiv ℝ P.u z‖ ≤ C*N^2 := by
  obtain ⟨B,hB,hgap⟩ := flat_gap_disk P hi
  obtain ⟨V,hV,hv⟩ := flat_harnack P hi
  obtain ⟨G,hG,hgrad⟩ := obstacle_gradient_bound
  let A := flatStretch s
  have hA : 0 < A := zero_lt_one.trans_le (one_le_flatStretch s)
  let C₁ := 4*(G+1)*(B+1)
  let C₂ := 1152*A*V
  refine ⟨max C₁ C₂,(by dsimp [C₁,C₂]; positivity),fun N hN z hz => ?_⟩
  have hN0 : 0 < N := zero_lt_one.trans_le hN
  have hN3 : 1 ≤ N^3 := one_le_pow₀ hN
  have hNs : N^2 ≤ N^3 := by nlinarith [mul_le_mul_of_nonneg_right hN (sq_nonneg N)]
  let w := flatCoordinate s a z
  have he : w.im = z.im - P.initial z.re := by simp [w,hi]; ring
  rcases le_or_gt (-N^2) w.im with h | h
  · have H := hgap N hN z.re ((flatCoordinate_horizontal s a z).trans hz)
    have hl := (P.bounds z).2
    have hb : max 0 (P.current z.re-z.im) ≤ (B+1)*N^2 := by
      apply max_le (by positivity)
      linarith
    have ht := hgrad ((isOpen_below P.current_lipschitz.continuous).measurableSet.diff (isOpen_below P.initial_lipschitz.continuous).measurableSet)
      P.smooth P.nonneg P.poisson z
    have h₁ := (sq_le_sq₀ (le_max_left _ _) (by positivity)).mpr hb
    have h₂ : ‖fderiv ℝ P.u z‖^2 ≤ 16*G*((B+1)*N^2)^2 := by nlinarith [mul_le_mul_of_nonneg_left hl hG.le,mul_le_mul_of_nonneg_left h₁ hG.le]
    have h₃ : G ≤ (G+1)^2 := by nlinarith [sq_nonneg G]
    have h₄ : ‖fderiv ℝ P.u z‖ ≤ C₁*N^2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (by dsimp [C₁]; positivity)).mp
      dsimp [C₁]
      nlinarith only [h₂,mul_le_mul_of_nonneg_right h₃ (sq_nonneg ((B+1)*N^2))]
    exact h₄.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · let r := N^2/(4*A)
    have hr : 0 < r := div_pos (sq_pos_of_pos hN0) (by positivity)
    have hrA : (4*A)*r = N^2 := mul_div_cancel₀ _ (by positivity)
    have hd (v : ℂ) (hv : v ∈ ball z r) : dist (flatCoordinate s a v) w < N^2/4 := by
      rw [flatCoordinate_dist]
      have H := mul_lt_mul_of_pos_left (mem_ball.mp hv) hA
      linarith
    have hY (v : ℂ) (hv : v ∈ ball z r) : (flatCoordinate s a v).im < -(N^2/2) := by
      have H := (flatCoordinate s a v-w).abs_im_le_norm
      rw [Complex.sub_im,← dist_eq_norm] at H
      linarith [hd v hv,le_abs_self ((flatCoordinate s a v).im-w.im),sq_pos_of_pos hN0]
    have hF : ball z r ⊆ below P.initial := by
      intro v hv
      have H := hY v hv
      rw [flatCoordinate_im] at H
      change v.im < P.initial v.re
      rw [hi]; linarith [sq_pos_of_pos hN0]
    have hU (v : ℂ) (hv' : v ∈ ball z r) : |P.u v| ≤ 36*V*N^4 := by
      have h := hY v hv'
      have H := hv v (show (flatCoordinate s a v).im < 0 by linarith [sq_pos_of_pos hN0])
      have hnorm := norm_le_norm_sub_add (flatCoordinate s a v) w
      have hh := hd v hv'
      rw [dist_eq_norm] at hh
      have hdist : ‖flatCoordinate s a v - Complex.I‖ ≤ 3*N^3 :=
        (norm_sub_le ..).trans (by rw [Complex.norm_I]; change ‖w‖ ≤ _ at hz; linarith)
      have hdist' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hdist
      rw [abs_of_nonneg (P.nonneg v)]
      apply le_of_mul_le_mul_left (a := N^2) _ (sq_pos_of_pos hN0)
      nlinarith only [H,mul_le_mul_of_nonneg_right h.le (P.nonneg v), mul_le_mul_of_nonneg_left hdist' hV.le, mul_nonneg hV.le (pow_nonneg hN0.le 6)]
    have H := harmonic_gradient_bound hr (show 0 < 36*V*N^4 by positivity) (P.harmonic_initial.mono hF) hU
    have h₁ : 8*(36*V*N^4)/r = C₂*N^2 := by dsimp [r,C₂]; field_simp; ring
    exact H.trans (h₁.trans_le (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)))

end Muskat.Proof
