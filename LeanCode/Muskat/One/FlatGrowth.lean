module

public import Muskat.One.BlowupData
public import Muskat.One.Chart

import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # Sublinear graph growth for an entire flat-initial profile

The gap disk gives a quadratic lower bound on the old graph. Monotonicity then
transfers this bound one gap into the initial half-plane, where half-plane
Harnack comparison controls the value from one fixed point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Real Complex
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem harmonic_disk_upper {u : ℂ → ℝ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (closedBall c R)) (hn : ∀ w ∈ sphere c R, 0 ≤ u w)
    (hz : z ∈ ball c R) : u z ≤ (R+dist z c)/(R-dist z c)*u c := by
  let r := dist z c
  have hr : r < R := hz
  let f := (R+r)/(R-r)
  have he : circleAverage (fun _z => f • u _z) c R = f*u c := by
    rw [circleAverage_fun_smul,HarmonicOnNhd.circleAverage_eq (hu.mono (by simp [abs_of_pos hR]))]; rfl
  rw [← poissonIntegral_reproduces hz hu]
  change circleAverage _ c R ≤ f*u c
  rw [← he]
  have cu := hu.continuousOn.mono sphere_subset_closedBall
  apply circleAverage_mono (((continuousOn_poissonKernel hz).mul cu).circleIntegrable hR.le)
    ((cu.const_smul f).circleIntegrable hR.le)
  intro w hw
  rw [abs_of_pos hR] at hw
  apply mul_le_mul_of_nonneg_right _ (hn _ hw)
  unfold poissonKernel
  rw [show w-c-(z-c) = w-z by abel,← dist_eq_norm,← dist_eq_norm,← dist_eq_norm,mem_sphere.mp hw]
  have H := dist_triangle w z c
  rw [mem_sphere.mp hw] at H
  change R ≤ dist w z + r at H
  have hD : 0 < dist w z := by linarith
  apply (div_le_iff₀ (sq_pos_of_pos hD)).mpr
  have hp := sub_pos.mpr hr
  have hf : 0 ≤ f := div_nonneg (add_nonneg hR.le dist_nonneg) hp.le
  have hle : (R-r)^2 ≤ (dist w z)^2 := (sq_le_sq₀ hp.le hD.le).mpr (by linarith)
  have hfe : f*(R-r) = R+r := div_mul_cancel₀ _ hp.ne'
  calc
    _ = f*(R-r)^2 := by linear_combination -(R-r)*hfe
    _ ≤ _ := mul_le_mul_of_nonneg_left hle hf

/-- Upper Harnack bound on the entire lower half-plane, normalized at `-I`. -/
theorem lower_halfplane_harnack {u : ℂ → ℝ} (hu : HarmonicOnNhd u {w | w.im < 0})
    (hn : ∀ w, 0 ≤ u w) {z : ℂ} (hz : z.im < 0) :
    (-z.im)*u z ≤ 2*‖z-I‖^2 * u (-I) := by
  let F (w : ℂ) := -I*((1+w)/(1-w))
  have fA {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ F w := by
    have H : 1-w ≠ 0 := sub_ne_zero.mpr (fun he => by simpa [← he] using hw)
    exact analyticAt_const.mul ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) H)
  have fL {w : ℂ} (hw : ‖w‖ < 1) : (F w).im < 0 := by
    have hn' : 1-w ≠ 0 := sub_ne_zero.mpr (fun he => by simpa [← he] using hw)
    change (-I*((1+w)/(1-w))).im < 0
    rw [neg_mul,Complex.neg_im,Complex.I_mul_im,neg_lt_zero,Complex.div_re]
    have hp := Complex.normSq_pos.mpr hn'
    have hsq := (sq_lt_sq₀ (norm_nonneg w) zero_le_one).mpr hw
    rw [Complex.sq_norm, Complex.normSq_apply] at hsq
    simp only [Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,zero_sub,zero_add]
    rw [← add_div]
    apply div_pos _ hp
    nlinarith
  let v := u ∘ F
  have hv : HarmonicOnNhd v (ball 0 1) := fun w hw =>
    harmonicAt_comp_analytic (hu _ (fL (mem_ball_zero_iff.mp hw))) (fA (mem_ball_zero_iff.mp hw))
  let q := (z+I)/(z-I)
  have hne : z-I ≠ 0 := sub_ne_zero.mpr (fun h => by norm_num [h] at hz)
  have Hnorm : ‖z-I‖^2 - ‖z+I‖^2 = -4*z.im := by
    rw [Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
    simp [Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]; ring
  have hq : ‖q‖ < 1 := by
    rw [show ‖q‖ = ‖z+I‖/‖z-I‖ from norm_div ..,div_lt_one (norm_pos_iff.mpr hne)]
    apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    linarith
  have hq' : 1 - q ≠ 0 := sub_ne_zero.mpr (fun h => by simp [← h] at hq)
  have hF : F q = z := by
    change -I*((1+q)/(1-q)) = z
    rw [← mul_div_assoc,div_eq_iff hq']
    dsimp [q]; field_simp [hne]; ring
  let R := (1+‖q‖)/2
  have hR : 0 < R := by dsimp [R]; positivity
  have hRs : R < 1 := by dsimp [R]; linarith
  have hqr : ‖q‖ < R := by dsimp [R]; linarith
  have H := harmonic_disk_upper hR (hv.mono (closedBall_subset_ball hRs)) (fun w _ => hn _) (mem_ball_zero_iff.mpr hqr)
  change v q ≤ _ * v 0 at H
  change u (F q) ≤ (R+dist q 0)/(R-dist q 0)*u (F 0) at H
  rw [hF,show F 0 = -I by simp [F],dist_zero_right] at H
  have eq : ‖z-I‖^2 * (1-‖q‖^2) = -4*z.im := by
    dsimp [q]; rw [norm_div,div_pow,mul_sub,mul_one,mul_div_cancel₀ _ (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))]; exact Hnorm
  have HH := (le_div_iff₀ (sub_pos.mpr hqr)).mp (by simpa [div_mul_eq_mul_div] using H)
  have h1 : (1-‖q‖)*u z ≤ 4*u (-I) := by
    dsimp [R] at HH
    nlinarith [mul_le_mul_of_nonneg_right hq.le (hn (-I))]
  have h2 : (1-‖q‖^2)*u z ≤ 8*u (-I) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (add_nonneg zero_le_one (norm_nonneg q)),mul_le_mul_of_nonneg_right hq.le (hn (-I))]
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg ‖z-I‖),congrArg (· * u z) eq]

/-- Coordinates straightening an affine initial line. The imaginary component is
the signed vertical difference from the line. -/
def flatCoordinate (s a : ℝ) (z : ℂ) : ℂ := (1-(s:ℂ)*I)*(z-(a:ℂ)*I)

theorem flatCoordinate_ne (s : ℝ) : (1-(s:ℂ)*I) ≠ 0 := by
  intro h; have H := congrArg Complex.re h; norm_num [Complex.mul_re] at H

@[simp] theorem flatCoordinate_im (s a : ℝ) (z : ℂ) : (flatCoordinate s a z).im = z.im-a-s*z.re := by
  simp [flatCoordinate,Complex.mul_re,Complex.mul_im]; ring

@[simp] theorem flatCoordinate_re (s a : ℝ) (z : ℂ) : (flatCoordinate s a z).re = z.re+s*(z.im-a) := by
  simp [flatCoordinate,Complex.mul_re,Complex.mul_im]

/-- The weak source vanishes throughout the initial fluid region. -/
theorem GraphObstacle.harmonic_initial {L : ℝ≥0} (P : GraphObstacle L) : HarmonicOnNhd P.u (below P.initial) := by
  have hD := isOpen_below P.initial_lipschitz.continuous
  have hw : WeakLap (below P.initial) P.u 0 := by
    intro φ hφ
    rw [(P.poisson.mono (subset_univ _)) φ hφ]
    apply setIntegral_congr_fun hD.measurableSet
    intro z hz
    have H : z ∉ below P.current \ below P.initial := fun H => H.2 hz
    simp [H]
  exact harmonic_of_weakLap_zero hD P.smooth.continuous.continuousOn hw

/-- A fixed interior reference point controls the harmonic field throughout the
affine initial half-plane. -/
theorem flat_harnack {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x) :
    ∃ V > 0, ∀ z : ℂ, (flatCoordinate s a z).im < 0 →
      -(flatCoordinate s a z).im * P.u z ≤ V*‖flatCoordinate s a z-I‖^2 := by
  let coeff := (1-(s:ℂ)*I)
  let F (z : ℂ) := z/coeff+(a:ℂ)*I
  have he (z : ℂ) : flatCoordinate s a (F z) = z := by dsimp [flatCoordinate,F,coeff]; rw [add_sub_cancel_right,mul_div_cancel₀ _ (flatCoordinate_ne s)]
  have he' (z : ℂ) : F (flatCoordinate s a z) = z := by dsimp [flatCoordinate,F,coeff]; rw [mul_div_cancel_left₀ _ (flatCoordinate_ne s),sub_add_cancel]
  have hhar := P.harmonic_initial
  have hF : HarmonicOnNhd (P.u ∘ F) {z : ℂ | z.im < 0} := by
    intro z hz
    apply harmonicAt_comp_analytic (hhar _ ?_) (by dsimp [F,coeff]; fun_prop)
    have heq := congrArg Complex.im (he z)
    rw [flatCoordinate_im] at heq
    change (F z).im < P.initial (F z).re
    rw [hi]; change z.im < 0 at hz; linarith
  refine ⟨2*(P.u (F (-I))+1),by linarith [show 0 ≤ P.u _ from P.nonneg (F (-I))],fun z hz => ?_⟩
  have H := lower_halfplane_harnack hF (fun w => P.nonneg _) hz
  change _ * P.u (F (flatCoordinate s a z)) ≤ 2*_*P.u (F (-I)) at H
  rw [he'] at H
  nlinarith [sq_nonneg ‖flatCoordinate s a z - I‖]

/-- The gap above a flat initial line grows at most like `|x|^(2/3)`. -/
theorem flat_gap_cubic {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x) :
    ∃ C > 0, ∀ x : ℝ, (P.current x - P.initial x)^3 ≤ C*(1+x^2) := by
  obtain ⟨V,hV,Hh⟩ := flat_harnack P hi
  let K := 16*(1+(L:ℝ)^2)
  let D := K*V*(2*(1+s^2)^2+2*s^2+2)+1
  have hK : 0 < K := by dsimp [K]; positivity
  have hpos : 0 < D := by dsimp [D]; positivity
  refine ⟨(2*D)^3+2*D, by positivity, fun x => ?_⟩
  let d := P.current x-P.initial x
  have hd : 0 ≤ d := sub_nonneg.mpr (P.nested x)
  rcases hd.eq_or_lt with h | h
  · change d^3 ≤ _; rw [← h,zero_pow (by decide : 3 ≠ 0)]; positivity
  let z : ℂ := ⟨x,P.initial x-d⟩
  let w := flatCoordinate s a z
  have hwim : w.im = -d := by simp [w,z,hi]; ring
  have hwre : w.re = (1+s^2)*x - s*d := by simp [w,z,hi]; ring
  have hk := Hh z (show w.im < 0 by rw [hwim]; linarith)
  change -w.im * P.u z ≤ V*‖w-I‖^2 at hk
  rw [hwim,neg_neg] at hk
  have hN : ‖w-I‖^2 ≤ (2*(1+s^2)^2+2*s^2+2)*(1+x^2+d^2) := by
    rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im,hwre,hwim,sub_zero]
    nlinarith [sq_nonneg ((1+s^2)*x+s*d),sq_nonneg (d-1),
      mul_nonneg (sq_nonneg s) (sq_nonneg x),mul_nonneg (sq_nonneg (1+s^2)) (sq_nonneg d),sq_nonneg x,sq_nonneg s]
  have hlow := (P.bounds z).1
  change (max 0 (P.current x-max (P.initial x) (P.initial x-d)))^2/K ≤ P.u z at hlow
  rw [max_eq_left (show P.initial x-d ≤ P.initial x by linarith),max_eq_right (show 0 ≤ P.current x-P.initial x from h.le)] at hlow
  change d^2/K ≤ _ at hlow
  have hd₃ : d^3 ≤ D*(1+x^2+d^2) := by
    have A := mul_le_mul_of_nonneg_left ((div_le_iff₀ hK).mp hlow) h.le
    have B := mul_le_mul_of_nonneg_left hk hK.le
    have C := mul_le_mul_of_nonneg_left hN (show 0 ≤ K*V by positivity)
    dsimp [D]
    nlinarith only [A,B,C,sq_nonneg x,sq_nonneg d]
  change d^3 ≤ _
  rcases le_or_gt d (2*D) with hsmall | hlarge
  · have hh := pow_le_pow_left₀ h.le hsmall 3
    nlinarith [mul_nonneg (show 0 ≤ (2*D)^3 by positivity) (sq_nonneg x),mul_nonneg hpos.le (sq_nonneg x)]
  · nlinarith [mul_le_mul_of_nonneg_right hlarge.le (sq_nonneg d),mul_nonneg (show 0 ≤ (2*D)^3 by positivity) (sq_nonneg x),show 0 ≤ (2*D)^3 by positivity]

end Muskat.Proof
