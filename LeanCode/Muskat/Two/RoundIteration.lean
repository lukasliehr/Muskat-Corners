module

public import Muskat.Two.CoordinateAmplitude

@[expose] public section

/-! # Scale iteration for a weakly quasisymmetric plane homeomorphism -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Two

/-- Uniform distortion for two comparable source radii. -/
def WeakRoundBound (F : ℂ → ℂ) (A : ℝ) : Prop :=
  ∀ x y z : ℂ, dist y x ≤ dist z x → dist (F y) (F x) ≤ A*dist (F z) (F x)

theorem WeakRoundBound.amplitude_at_pair {F : ℂ → ℂ} {A : ℝ} (H : WeakRoundBound F A) (cF : Continuous F)
    (x y : ℂ) : coordinateAmplitude F x (dist y x) ≤ A*dist (F y) (F x) := by
  obtain ⟨z,hz,he⟩ := coordinateAmplitude_attained cF x (dist y x)
  rw [max_eq_left dist_nonneg] at hz
  exact he ▸ (dist_eq_norm (F z) (F x) ▸ H x z y (mem_closedBall.mp hz))

theorem WeakRoundBound.double_upper {F : ℂ → ℂ} {A : ℝ} (H : WeakRoundBound F A) (cF : Continuous F)
    (hA : 0 ≤ A) (x : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    coordinateAmplitude F x (2*r) ≤ (1+A)*coordinateAmplitude F x r := by
  obtain ⟨z,hz,he⟩ := coordinateAmplitude_attained cF x (2*r)
  rw [max_eq_left (mul_nonneg (by norm_num) hr)] at hz
  let m := (x+z)/2
  have hm : m-x=(z-x)/2 := by dsimp [m]; ring
  have hzm : z-m=(z-x)/2 := by dsimp [m]; ring
  have hmid : dist m x = dist z x/2 := by rw [dist_eq_norm,hm,norm_div,dist_eq_norm]; norm_num
  have heq : dist z m = dist x m := by rw [dist_comm x m,dist_eq_norm,dist_eq_norm,hzm,hm]
  have hb : dist (F m) (F x) ≤ coordinateAmplitude F x r := by
    rw [dist_eq_norm]; apply coordinateAmplitude_bound cF
    rw [max_eq_left hr]; exact mem_closedBall.mpr (hmid.trans_le (by linarith [mem_closedBall.mp hz]))
  have hp := H m z x heq.le
  rw [dist_comm (F x) (F m)] at hp
  have h := dist_triangle (F z) (F m) (F x)
  rw [← he,← dist_eq_norm]
  nlinarith only [h,hp,hb,mul_le_mul_of_nonneg_left hb hA]

theorem WeakRoundBound.double_lower {F : ℂ ≃ₜ ℂ} {A : ℝ} (H : WeakRoundBound F A) (hA : 0 < A)
    (x : ℂ) {r : ℝ} (hr : 0 < r) :
    (1+1/(2*A))*coordinateAmplitude F x r ≤ coordinateAmplitude F x (2*r) := by
  let M := coordinateAmplitude F x r
  have hM : 0 < M := coordinateAmplitude_pos F.continuous F.injective _ hr
  obtain ⟨y,hy,he⟩ := coordinateAmplitude_attained F.continuous x r
  rw [max_eq_left hr.le] at hy
  let s := 1/(2*A)
  have hs : 0 < s := by dsimp [s]; positivity
  let z := F.symm (F y+s • (F y-F x))
  have hz : F z = F y+s • (F y-F x) := F.apply_symm_apply _
  have hzy : dist (F z) (F y) = s*M := by
    rw [hz,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs,he]
  have hdist : dist z y < r := by
    by_contra! h
    have H' := H y x z ((dist_comm y x ▸ mem_closedBall.mp hy).trans h)
    rw [dist_comm (F x) (F y),dist_eq_norm (F y) (F x),he,hzy] at H'
    change M ≤ A*(s*M) at H'
    have hprod : A*s=(1/2:ℝ) := by dsimp [s]; field_simp [hA.ne']
    rw [← mul_assoc,hprod] at H'
    linarith
  have hzx : dist z x ≤ 2*r := (dist_triangle z y x).trans (by linarith [mem_closedBall.mp hy])
  have hb := coordinateAmplitude_bound F.continuous (z := x) (w := z) (r := 2*r)
    (mem_closedBall.mpr (hzx.trans (le_max_left ..)))
  rw [hz,show F y+s • (F y-F x)-F x=(1+s) • (F y-F x) by rw [add_smul,one_smul]; abel,
    norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0 < 1+s),he] at hb
  exact hb

theorem WeakRoundBound.dyadic_bounds {F : ℂ ≃ₜ ℂ} {A : ℝ} (H : WeakRoundBound F A) (hA : 0 < A)
    (x : ℂ) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    (1+1/(2*A))^n*coordinateAmplitude F x r ≤ coordinateAmplitude F x (2^n*r) ∧
    coordinateAmplitude F x (2^n*r) ≤ (1+A)^n*coordinateAmplitude F x r := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < 2^n*r := by positivity
    rw [pow_succ (2:ℝ),show 2^n*2*r=2*(2^n*r) by ring,pow_succ,pow_succ]
    constructor
    · exact (mul_le_mul_of_nonneg_left ih.1 (by positivity : 0 ≤ 1+1/(2*A))).trans'
        (le_of_eq (by ring)) |>.trans (H.double_lower hA x hn)
    · exact (H.double_upper F.continuous hA.le x hn.le).trans ((mul_le_mul_of_nonneg_left ih.2
        (by positivity : 0 ≤ 1+A)).trans_eq (by ring))

end Muskat.Two
