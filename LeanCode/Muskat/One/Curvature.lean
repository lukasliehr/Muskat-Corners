module

public import Muskat.One.ReleasedAnalytic

@[expose] public section

/-! # Interior control of the free-boundary hodograph -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- Cauchy's second derivative estimate using only an upper bound for the real
part of a holomorphic function displaced to the center of the disk. -/
theorem norm_deriv_deriv_le_of_re {G : ℂ → ℂ} {c : ℂ} {R M : ℝ} (hR : 0 < R) (hM : 0 < M)
    (hG : AnalyticOnNhd ℂ G (ball c R)) (hRe : ∀ z ∈ ball c R, (G z - G c).re ≤ M) :
    ‖deriv (deriv G) c‖ ≤ 16 * M / R^2 := by
  let F (z : ℂ) := G (z+c) - G c
  have hA : AnalyticOnNhd ℂ F (ball 0 R) := by
    intro z hz
    have H : z+c ∈ ball c R := by simpa [mem_ball,dist_eq_norm] using hz
    exact ((hG _ H).comp (f := fun w : ℂ => w+c) (x := z) (show AnalyticAt ℂ (fun w : ℂ => w+c) z by fun_prop)).sub analyticAt_const
  have h₀ : F 0 = 0 := by simp [F]
  have hre : MapsTo F (ball 0 R) {z | z.re ≤ M} := fun z hz => hRe _ (by simpa [mem_ball,dist_eq_norm] using hz)
  have hR' : 0 < R/2 := by linarith
  have hFC := (hA.differentiableOn.diffContOnCl_ball (closedBall_subset_ball (show R/2 < R by linarith)))
  have hb (z : ℂ) (hz : z ∈ sphere 0 (R/2)) : ‖F z‖ ≤ 2*M := by
    have hnorm : ‖z‖ = R/2 := by simpa [mem_sphere] using hz
    have hz' : z ∈ ball 0 R := by rw [mem_ball_zero_iff,hnorm]; linarith
    have hw := Complex.borelCaratheodory_zero hM hA.differentiableOn hre hR hz' h₀
    apply hw.trans
    rw [hnorm]
    apply (div_le_iff₀ (by linarith)).mpr
    ring_nf
    rfl
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hR' hFC hb
  have hfirst : deriv F = fun z => deriv G (z+c) := by
    funext z
    simp [F,deriv_comp_add_const]
  rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst, deriv_comp_add_const, zero_add] at he
  apply he.trans
  norm_num [Nat.factorial]
  field_simp
  ring_nf
  rfl

/-- On an interior disk of newly swept fluid, the derivative of the hodograph is
controlled by the value of the obstacle witness at the center. -/
theorem freeHodograph_deriv_disk (S : OneFluid) {t : ℝ} (ht : 0 < t)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hB : ball c R ⊆ sweptStrip S t) :
    ‖deriv (freeHodograph S t) c‖ ≤ 16 * (witness S t c + R^2) / R^2 := by
  let P (z : ℂ) := (c.re : ℂ) - freeHodograph S t z
  have hP : AnalyticOnNhd ℂ P (ball c R) := fun z hz =>
    analyticAt_const.sub (freeHodograph_analytic S ht z (hB hz))
  obtain ⟨G,hdG⟩ := hP.differentiableOn.isExactOn_ball
  have hGa : AnalyticOnNhd ℂ G (ball c R) :=
    DifferentiableOn.analyticOnNhd (fun z hz => (hdG z hz).differentiableAt.differentiableWithinAt) isOpen_ball
  let u := witness S t
  let A (z : ℂ) := (1/2 : ℝ)*(z.re-c.re)^2
  have dA (z : ℂ) : HasFDerivAt A ((z.re-c.re) • Complex.reCLM) z := by
    have hh := (((hasDerivAt_pow 2 (z.re-c.re)).comp_hasFDerivAt z
      (Complex.reCLM.hasFDerivAt.sub_const c.re)).const_mul (1/2 : ℝ))
    simpa [A,Function.comp_def,smul_smul] using hh
  have reG (z : ℂ) (hz : z ∈ ball c R) : (G z - G c).re = (u z - A z) - (u c - A c) := by
    let f := fun z => (G z).re - (u z-A z)
    have hDf (w : ℂ) (hw : w ∈ ball c R) : HasFDerivAt f (0 : ℂ →L[ℝ] ℝ) w := by
      have hw' := (Complex.reCLM.hasFDerivAt.comp w ((hdG w hw).hasFDerivAt.restrictScalars ℝ)).sub
        (((witness_spec S ht).1.differentiable (by decide) w).hasFDerivAt.sub (dA w))
      apply hw'.congr_fderiv
      apply ContinuousLinearMap.ext
      intro v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
      nth_rw 1 [hv]
      simp only [map_add,map_smul,zero_apply]
      change v.re * ((1 * P w).re - (fderiv ℝ u w 1 - (w.re-c.re) * (1 : ℂ).re)) +
        v.im * ((Complex.I * P w).re - (fderiv ℝ u w Complex.I - (w.re-c.re) * Complex.I.re)) = 0
      simp [P,freeHodograph,u,Complex.mul_re]
      right
      ring
    have hconv := (convex_ball c R).is_const_of_fderivWithin_eq_zero
      (fun w hw => (hDf w hw).differentiableAt.differentiableWithinAt)
      (fun w hw => (hDf w hw).hasFDerivWithinAt.fderivWithin (isOpen_ball.uniqueDiffWithinAt hw))
      hz (mem_ball_self hR)
    change (G z).re - (u z-A z) = (G c).re - (u c-A c) at hconv
    rw [Complex.sub_re]
    linarith
  have hM : 0 < u c + R^2 := add_pos_of_nonneg_of_pos (witness_nonneg S t c) (sq_pos_of_pos hR)
  have negG : AnalyticOnNhd ℂ (-G) (ball c R) := fun w hw => (hGa w hw).neg
  have hest := norm_deriv_deriv_le_of_re hR hM negG (fun z hz => by
    have h := reG z hz
    have hy := (z-c).abs_re_le_norm
    have hzr := mem_ball.mp hz
    rw [dist_eq_norm] at hzr
    rw [Complex.sub_re] at hy h
    have hs : (z.re-c.re)^2 ≤ R^2 := sq_le_sq.mpr (by rw [abs_of_pos hR]; linarith)
    simp [A] at h
    simp only [Pi.neg_apply,Complex.sub_re,Complex.neg_re]
    have hu : 0 ≤ u z := witness_nonneg S t z
    linarith [sq_nonneg R])
  have hEq : deriv (-G) =ᶠ[𝓝 c] (fun w => freeHodograph S t w - (c.re : ℂ)) := by
    filter_upwards [ball_mem_nhds c hR] with w hw
    rw [((hdG w hw).neg).deriv]
    simp [P]
  rw [hEq.deriv_eq, deriv_sub_const] at hest
  exact hest

/-- A Lipschitz subgraph height varies by at most `(1+L)` times the planar distance
when both horizontal and vertical coordinates move. -/
theorem graph_depth_dist {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (z w : ℂ) :
    |(g z.re-z.im) - (g w.re-w.im)| ≤ (L+1:ℝ) * dist z w := by
  have hw := hg.dist_le_mul z.re w.re
  rw [Real.dist_eq,Real.dist_eq] at hw
  have hr := Complex.abs_re_le_norm (z-w)
  have hi := Complex.abs_im_le_norm (z-w)
  rw [Complex.sub_re, ← dist_eq_norm] at hr
  rw [Complex.sub_im, ← dist_eq_norm] at hi
  have h := abs_sub (g z.re-g w.re) (z.im-w.im)
  rw [show (g z.re-z.im)-(g w.re-w.im) = (g z.re-g w.re)-(z.im-w.im) by ring]
  linarith [mul_le_mul_of_nonneg_left hr L.coe_nonneg]

/-- The derivative of the hodograph in a fixed-size portion of a gap is uniformly
bounded in terms of the spatial Lipschitz constant only, up to the free boundary. -/
theorem freeHodograph_deriv_uniform (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t x : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ below (S.f t))
    (hnear : dist z (apex (S.f t) x) ≤ (S.f t x - S.f 0 x) / (4 * (L+1:ℝ))) :
    ‖deriv (freeHodograph S t) z‖ ≤ 16 * (64 * (L+1:ℝ)^2 + 1) := by
  let c := apex (S.f t) x
  let K := (L:ℝ)+1
  let d := S.f t z.re - z.im
  let r := d/(2*K)
  have hK : 0 < K := by dsimp [K]; positivity
  have hd : 0 < d := sub_pos.mpr hz
  have hr : 0 < r := div_pos hd (by positivity)
  have hnorm : r * (2*K) = d := div_mul_cancel₀ _ (by positivity)
  have hnear' : dist z c * (4*K) ≤ S.f t x - S.f 0 x := (le_div_iff₀ (by positivity)).mp hnear
  have dsmall : d ≤ K * dist z c := by
    have H := graph_depth_dist (graph_lipschitz S hL ht.le) z c
    change |d - (S.f t x - S.f t x)| ≤ K * dist z c at H
    simpa [abs_of_pos hd] using H
  have hrsmall : 2*r ≤ dist z c := by
    apply le_of_mul_le_mul_right (a := K) _ hK
    nlinarith
  have hB : ball z r ⊆ sweptStrip S t := by
    intro w hw
    have hrw := mem_ball.mp hw
    have H := graph_depth_dist (graph_lipschitz S hL ht.le) w z
    have H₀ := graph_depth_dist hL w c
    have hwc := dist_triangle w z c
    have hwc' : dist w c ≤ 2 * dist z c := by linarith [dist_nonneg (x := z) (y := c)]
    change |(S.f 0 w.re - w.im) - (S.f 0 x - S.f t x)| ≤ K * dist w c at H₀
    change |(S.f t w.re-w.im)-d| ≤ K * dist w z at H
    have hbound := mul_le_mul_of_nonneg_left hwc' hK.le
    have hd' := mul_lt_mul_of_pos_left hrw hK
    exact ⟨by linarith [(abs_le.mp H₀).2], by linarith [(abs_le.mp H).1]⟩
  let a := apex (S.f t) z.re
  have ha : witness S t a = 0 := le_antisymm (le_of_not_gt fun h => (lt_irrefl (S.f t z.re))
    ((witness_pos_iff S ht _).mp h)) (witness_nonneg S t _)
  have hA := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet
  have hu := quadratic_growth_at_zero hA (witness_continuous S t) (witness_nonneg S t) (witness_weak S ht.le) ha z
  have hdis : dist z a = d := by
    simp [Complex.dist_eq_re_im,a,apex,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr (show z.im < S.f t z.re from hz)),d]
  rw [hdis] at hu
  apply (freeHodograph_deriv_disk S ht hr hB).trans
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  change _ ≤ 16 * (64*K^2+1) * r^2
  rw [← hnorm] at hu
  nlinarith

end Muskat.Proof
