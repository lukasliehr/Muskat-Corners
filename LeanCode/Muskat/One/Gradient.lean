module

public import Muskat.Analysis.BoundaryGradient
public import Muskat.One.Growth

@[expose] public section

/-! # The uniform gradient inequality for nonnegative Poisson solutions

At each scale the harmonic replacement differs from the original function by at
most the squared radius. Differences of consecutive dyadic replacements therefore
have summably small gradients. Differentiability identifies their limiting gradient.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- Real harmonic gradient bound in a disk. -/
theorem harmonic_gradient_bound {u : ℂ → ℝ} {c : ℂ} {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (hu : HarmonicOnNhd u (ball c r)) (hb : ∀ w ∈ ball c r, |u w| ≤ e) :
    ‖fderiv ℝ u c‖ ≤ 8*e/r := by
  obtain ⟨G,hG,hEq⟩ := hu.exists_analyticOnNhd_ball_re_eq
  have hz : c ∈ ball c r := mem_ball_self hr
  have dG := (hG c hz).differentiableAt.hasDerivAt
  have ha : DifferentiableOn ℂ (fun z => Complex.I*G z) (ball c r) := hG.differentiableOn.const_mul _
  have hd := norm_deriv_le_of_im_near_const (G := fun z => Complex.I*G z) hr he ha (b := 0) (fun w hw => by
    rw [Complex.I_mul_im,sub_zero]; exact (congrArg abs (hEq hw)).le.trans (hb w hw))
  rw [(dG.const_mul _).deriv,norm_mul,Complex.norm_I,one_mul] at hd
  have hh : HasFDerivAt u _ c := (Complex.reCLM.hasFDerivAt.comp c (dG.hasFDerivAt.restrictScalars ℝ)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (ball_mem_nhds c hr) (fun w hw => (hEq hw).symm))
  rw [hh.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  change |(v * deriv G c).re| ≤ _
  exact (Complex.abs_re_le_norm _).trans (by rw [norm_mul,mul_comm]; exact mul_le_mul_of_nonneg_right hd (norm_nonneg _))

/-- Local comparison against the harmonic replacement using two
distributional subharmonicity inequalities on a neighborhood of the disk. -/
theorem replacement_bounds_local {U : Set ℂ} {u : ℂ → ℝ} (cu : Continuous u)
    (c : ℂ) {r : ℝ} (hr : 0 < r) (hball : ball c r ⊆ U)
    (sub : WeakSubharmonic U u) (hh : WeakSubharmonic U ((fun z : ℂ => (c.re-z.re)^2)-u)) :
    ∀ w ∈ ball c r, u w ≤ poissonExtension c r u w ∧ poissonExtension c r u w ≤ u w + r^2 := by
  let P := poissonExtension c r u
  have hc : ContinuousOn P (closure (ball c r)) := closure_ball c hr.ne' ▸ continuousOn_poissonExtension hr cu.continuousOn
  have hp := poissonExtension_harmonic (c := c) hr cu.continuousOn
  have eq (z : ℂ) (hz : z ∈ frontier (ball c r)) : P z = u z := poissonExtension_eqOn u (frontier_ball_subset_sphere hz)
  have hl := boundedHarmonicComparison_of_weakSubharmonic cu.continuousOn sub _ isOpen_ball isBounded_ball hball
    P hc hp (fun w hw => (eq w hw).ge)
  let q (z : ℂ) := (c.re-z.re)^2
  have cq : ContDiff ℝ 2 q := (contDiff_const.sub Complex.reCLM.contDiff).pow 2
  have hu' := boundedHarmonicComparison_of_weakSubharmonic (cq.continuous.sub cu).continuousOn (show WeakSubharmonic U (q-u) from hh) _ isOpen_ball isBounded_ball
    hball ((fun _ => r^2) - P) (continuousOn_const.sub hc) ((harmonicOnNhd_const _).sub hp) (fun w hw => by
      change q w - u w ≤ r^2-P w
      rw [eq w hw]
      apply sub_le_sub_right
      have hy := (c-w).abs_re_le_norm
      rw [← dist_eq_norm,dist_comm c w,mem_sphere.mp (frontier_ball_subset_sphere hw),Complex.sub_re] at hy
      exact sq_le_sq.mpr (by simpa [abs_of_pos hr] using hy))
  intro w hw
  refine ⟨hl w hw,?_⟩
  have h := hu' w hw
  change (c.re-w.re)^2 - u w ≤ r^2-P w at h
  change P w ≤ _
  linarith [sq_nonneg (c.re-w.re)]

theorem replacement_bounds {u : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A) (cu : Continuous u)
    (hu : WeakLap univ u (A.indicator fun _ => 1)) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    ∀ w ∈ ball c r, u w ≤ poissonExtension c r u w ∧ poissonExtension c r u w ≤ u w + r^2 := by
  have sub := hu.subharmonic (Eventually.of_forall (fun w => by by_cases hw : w ∈ A <;> simp [hw]))
  let q (z : ℂ) := (c.re-z.re)^2
  have cq : ContDiff ℝ 2 q := (contDiff_const.sub Complex.reCLM.contDiff).pow 2
  have H := weakLap_of_contDiffAt (U := univ) MeasurableSet.univ (fun _ _ => cq.contDiffAt)
  have hq : Δ q = fun _ => 2 := by
    funext y
    exact (laplacian_const_sub_comp (k := fun z : ℂ => z.re^2) (Complex.reCLM.contDiff.pow 2) c y).trans
      (laplacian_re_sq _)
  rw [hq] at H
  have hd := H.sub hu cq.continuous.locallyIntegrable cu.locallyIntegrable continuous_const.locallyIntegrable
    (continuous_const.locallyIntegrable.indicator hA)
  have hh : WeakSubharmonic univ (q-u) := hd.subharmonic (Eventually.of_forall (fun w => by
    by_cases hw : w ∈ A <;> simp [hw]))
  exact replacement_bounds_local cu c hr (subset_univ _) sub hh

/-- The derivative at the center differs by at most `48R` from the derivative
of the harmonic replacement. This estimate does not require `u` to be positive. -/
theorem poisson_gradient_error_at {u : ℂ → ℝ} (cu : Continuous u)
    (c : ℂ) (dc : DifferentiableAt ℝ u c) {R : ℝ} (hR : 0 < R)
    (bounds : ∀ {r : ℝ}, 0 < r → r ≤ R → ∀ {w}, w ∈ ball c r →
      u w ≤ poissonExtension c r u w ∧ poissonExtension c r u w ≤ u w+r^2) :
    ‖fderiv ℝ u c - fderiv ℝ (poissonExtension c R u) c‖ ≤ 48*R := by
  let P (r : ℝ) := poissonExtension c r u
  let D (r : ℝ) := fderiv ℝ (P r) c
  let du := fderiv ℝ u c
  have har {r : ℝ} (hr : 0 < r) : HarmonicOnNhd (P r) (ball c r) := poissonExtension_harmonic hr cu.continuousOn
  have changeScale (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) : ‖D (r/2)-D r‖ ≤ 16*r := by
    have h₁ := har (half_pos hr)
    have h₂ := (har hr).mono (ball_subset_ball (half_le_self hr.le))
    have hc := mem_ball_self (x := c) (half_pos hr)
    have H := harmonic_gradient_bound (half_pos hr) (sq_pos_of_pos hr) (h₁.sub h₂) (fun z hz => by
      obtain ⟨l₁,u₁⟩ := bounds (half_pos hr) ((half_le_self hr.le).trans hrR) hz
      obtain ⟨l₂,u₂⟩ := bounds hr hrR (ball_subset_ball (half_le_self hr.le) hz)
      change |poissonExtension c (r/2) u z-poissonExtension c r u z| ≤ r^2
      exact abs_le.mpr ⟨by linarith, by nlinarith [sq_nonneg r]⟩)
    rw [fderiv_sub ((h₁ _ hc).1.differentiableAt (by decide)) ((h₂ _ hc).1.differentiableAt (by decide))] at H
    exact H.trans ((div_le_iff₀ (half_pos hr)).mpr (by nlinarith))
  let r (n : ℕ) := R*(1/2:ℝ)^n
  have hr {n : ℕ} : 0 < r n := by dsimp [r]; positivity
  have hrR (n : ℕ) : r n ≤ R := by
    exact mul_le_of_le_one_right hR.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hs (n : ℕ) : r (n+1) = r n/2 := by dsimp [r]; rw [pow_succ]; ring
  have htel (n : ℕ) : ‖D (r n)-D R‖ ≤ 32*(R-r n) := by
    induction n with
    | zero => simp [r]
    | succ n ih =>
      have H := norm_sub_le_norm_sub_add_norm_sub (D (r (n+1))) (D (r n)) (D R)
      rw [hs] at H ⊢
      linarith [changeScale (r n) hr (hrR n)]
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa [r] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul R
  let a (z : ℂ) := u c + du (z-c)
  have dh : HasFDerivAt a du c := by simpa [a] using ((du.hasFDerivAt (x := c-c)).comp (f := fun z : ℂ => z-c) c ((hasFDerivAt_id c).sub_const c)).const_add (u c)
  have ha : HarmonicOnNhd a univ := fun z _ => (harmonicAt_const _).add
    ((show AnalyticAt ℂ (fun z : ℂ => z-c) z by fun_prop).harmonicAt.comp_CLM du)
  have he := dc.hasFDerivAt.isLittleO.bound hR
  obtain ⟨δ,hδ,hδb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp he
  have small : ∀ᶠ n in atTop, r n < δ ∧ r n < R := by
    filter_upwards [hlim (Iio_mem_nhds hδ),hlim (Iio_mem_nhds hR)] with n hn hR using ⟨hn,hR⟩
  obtain ⟨n,hδn,hrn⟩ := small.exists
  have hh (z : ℂ) (hz : z ∈ ball c (r n)) : |P (r n) z - a z| ≤ (R+r n)*r n := by
    have hb' := hδb (closedBall_subset_closedBall hδn.le (ball_subset_closedBall hz))
    change |u z - u c - du (z-c)| ≤ R * ‖z-c‖ at hb'
    have hd' := mem_ball_iff_norm.mp hz
    have ht := mul_le_mul_of_nonneg_left hd'.le hR.le
    obtain ⟨l,v⟩ := bounds hr hrn.le hz
    change |poissonExtension c (r n) u z - (u c + du (z-c))| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp hb').1,sq_nonneg (r n)],by linarith [(abs_le.mp hb').2]⟩
  have H := harmonic_gradient_bound hr (mul_pos (add_pos hR hr) hr) ((har hr).sub (ha.mono (subset_univ _))) hh
  rw [fderiv_sub ((har hr _ (mem_ball_self hr)).1.differentiableAt (by decide)) dh.differentiableAt,dh.fderiv] at H
  change ‖D (r n)-du‖ ≤ _ at H
  have hq : 8*((R+r n)*r n)/r n = 8*(R+r n) := by field_simp [hr.ne']
  rw [hq, norm_sub_rev] at H
  have HH := norm_sub_le_norm_sub_add_norm_sub du (D (r n)) (D R)
  change ‖du-D R‖ ≤ 48*R
  linarith [htel n, (hr (n := n)).le]

theorem poisson_gradient_error_local {u : ℂ → ℝ} (hdiff : ContDiff ℝ 1 u)
    (c : ℂ) {R : ℝ} (hR : 0 < R)
    (bounds : ∀ {r : ℝ}, 0 < r → r ≤ R → ∀ {w}, w ∈ ball c r →
      u w ≤ poissonExtension c r u w ∧ poissonExtension c r u w ≤ u w+r^2) :
    ‖fderiv ℝ u c - fderiv ℝ (poissonExtension c R u) c‖ ≤ 48*R := by
  exact poisson_gradient_error_at hdiff.continuous c (hdiff.differentiable (by decide) c) hR bounds

theorem poisson_gradient_error {A : Set ℂ} (hA : MeasurableSet A) {u : ℂ → ℝ}
    (hdiff : ContDiff ℝ 1 u) (hu : WeakLap univ u (A.indicator fun _ => 1)) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    ‖fderiv ℝ u c - fderiv ℝ (poissonExtension c R u) c‖ ≤ 48*R := by
  exact poisson_gradient_error_local hdiff c hR
    (fun hr _ _ hw => replacement_bounds hA hdiff.continuous hu c hr _ hw)

/-- Uniform inequality `|∇u|² ≤ C u`. The nonnegative source can be the indicator
of any measurable set, with no geometric assumptions on the set. -/
theorem obstacle_gradient_bound : ∃ C > 0, ∀ {A : Set ℂ}, MeasurableSet A → ∀ {u : ℂ → ℝ},
    ContDiff ℝ 1 u → (∀ z, 0 ≤ u z) → WeakLap univ u (A.indicator fun _ => 1) →
    ∀ z, ‖fderiv ℝ u z‖ ^ 2 ≤ C * u z := by
  refine ⟨(192:ℝ)^2,by norm_num,?_⟩
  intro A hA u hdiff hn hu c
  by_cases h0 : u c = 0
  · have hm : IsLocalMin u c := Eventually.of_forall (fun w => h0 ▸ hn w)
    simp [hm.fderiv_eq_zero,h0]
  have hpos := lt_of_le_of_ne (hn c) (Ne.symm h0)
  let R := Real.sqrt (u c)
  have hR : 0 < R := Real.sqrt_pos.mpr hpos
  have hR2 : R^2 = u c := Real.sq_sqrt hpos.le
  let P (r : ℝ) := poissonExtension c r u
  let D (r : ℝ) := fderiv ℝ (P r) c
  let du := fderiv ℝ u c
  have cu := hdiff.continuous
  have har {r : ℝ} (hr : 0 < r) : HarmonicOnNhd (P r) (ball c r) := poissonExtension_harmonic hr cu.continuousOn
  have bounds {r : ℝ} (hr : 0 < r) {w : ℂ} (hw : w ∈ ball c r) := replacement_bounds hA cu hu c hr w hw
  have large : ‖D R‖ ≤ 128*R := by
    refine le_trans (harmonic_gradient_bound (half_pos hR) (e := 4*(u c+R^2)) (by positivity)
      ((har hR).mono (ball_subset_ball (half_le_self hR.le))) (fun w hw => ?_)) ?_
    · have hB := poissonIntegral_le_four_average hR (mem_ball.mp hw).le cu hn
      have he := circleAverage_le_quadratic hA cu hu c hR
      have hw' := ball_subset_ball (half_le_self hR.le) hw
      have hp := (hn w).trans (bounds hR hw').1
      change |poissonExtension c R u w| ≤ _
      rw [abs_of_nonneg hp,poissonExtension,if_pos hw']
      linarith
    · apply (div_le_iff₀ (half_pos hR)).mpr
      nlinarith [hR2]
  have happ := poisson_gradient_error hA hdiff hu c hR
  change ‖du - D R‖ ≤ 48*R at happ
  have hsum : ‖du‖ ≤ 192*R := by linarith [norm_le_norm_sub_add du (D R)]
  change ‖du‖^2 ≤ 192^2 * u c
  rw [← hR2]
  nlinarith [sq_le_sq₀ (norm_nonneg du) (by positivity : 0 ≤ 192*R) |>.mpr hsum]

end Muskat.Proof
