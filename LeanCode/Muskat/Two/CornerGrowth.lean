module

public import Muskat.Two.RoundIteration
public import Muskat.Two.NormalizedCornerMap

@[expose] public section

/-! Scale-independent upper polynomial growth and lower bounds on fixed
circles for normalized, weakly quasisymmetric plane coordinates. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem normalized_norm_formula {F : ℂ → ℂ} (hF : Continuous F) (c : ℂ) (r : ℝ) (z : ℂ) :
    ‖normalizedCornerMap F c r z‖ = ‖F (zoom c r z)-F c‖/coordinateAmplitude F c r := by
  rw [normalizedCornerMap,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (coordinateAmplitude_nonneg hF c r),inv_mul_eq_div]

theorem WeakRoundBound.normalized_polynomial {F : ℂ ≃ₜ ℂ} {A : ℝ} (H : WeakRoundBound F A) (hA : 0 < A) :
    ∃ k : ℕ, ∀ (c : ℂ) {r : ℝ}, 0 < r → ∀ R ≥ 1, ∀ z ∈ closedBall (0:ℂ) R,
      ‖normalizedCornerMap F c r z‖ ≤ 2^k*R^k := by
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1+A) (by norm_num : (1:ℝ) < 2)
  refine ⟨k,?_⟩
  intro c r hr R hR z hz
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near hR (by norm_num : (1:ℝ)<2)
  let N := coordinateAmplitude F c r
  have hp : 0 < N := coordinateAmplitude_pos F.continuous F.injective _ hr
  have hnear : zoom c r z ∈ closedBall c (max ((2:ℝ)^(n+1)*r) 0) := by
    rw [mem_closedBall_iff_norm,zoom,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le,max_eq_left (by positivity)]
    exact (mul_le_mul_of_nonneg_left ((mem_closedBall_zero_iff.mp hz).trans hn'.le) hr.le).trans_eq (mul_comm ..)
  have he := (coordinateAmplitude_bound F.continuous hnear).trans (H.dyadic_bounds hA c hr (n+1)).2
  rw [normalized_norm_formula F.continuous,div_le_iff₀ hp]
  apply he.trans
  apply mul_le_mul_of_nonneg_right _ hp.le
  calc
    (1+A)^(n+1) ≤ ((2:ℝ)^k)^(n+1) := pow_le_pow_left₀ (by positivity) hk.le _
    _ = ((2:ℝ)^(n+1))^k := by rw [← pow_mul,← pow_mul,Nat.mul_comm]
    _ ≤ (2*R)^k := pow_le_pow_left₀ (by positivity) (by rw [pow_succ]; linarith) _
    _ = _ := mul_pow .. 

theorem WeakRoundBound.normalized_sphere_lower {F : ℂ ≃ₜ ℂ} {A : ℝ} (H : WeakRoundBound F A) (hA : 0 < A)
    {R : ℝ} (hR : 0 < R) : ∃ δ > 0, ∀ (c : ℂ) {r : ℝ}, 0 < r → ∀ z ∈ sphere (0:ℂ) R,
      δ ≤ ‖normalizedCornerMap F c r z‖ := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/R) (by norm_num : (1:ℝ)<2)
  let P := (1+A)^n
  have hP : 0 < P := by dsimp only [P]; positivity
  refine ⟨1/(P*A),by positivity,?_⟩
  intro c r hr z hz
  have hp := coordinateAmplitude_pos F.continuous F.injective c hr
  have hR' : 1 ≤ (2:ℝ)^n*R := (div_lt_iff₀ hR).mp hn |>.le
  have hg := coordinateAmplitude_mono F.continuous c (show r ≤ (2:ℝ)^n*(r*R) by nlinarith [mul_le_mul_of_nonneg_left hR' hr.le])
  have he := H.amplitude_at_pair F.continuous c (zoom c r z)
  have hd : dist (zoom c r z) c = r*R := by
    rw [dist_eq_norm,zoom,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hr.le]
    rw [show ‖z‖=R by simpa only [mem_sphere,dist_zero_right] using hz]
  rw [hd,dist_eq_norm] at he
  have hb : coordinateAmplitude F c r ≤ P*(A*‖F (zoom c r z)-F c‖) :=
    hg.trans ((H.dyadic_bounds hA c (mul_pos hr hR) n).2.trans (mul_le_mul_of_nonneg_left he hP.le))
  rw [normalized_norm_formula F.continuous,div_le_div_iff₀ (mul_pos hP hA) hp,one_mul]
  exact hb.trans_eq (by ring)

end Muskat.Two
