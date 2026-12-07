module

public import Muskat.One.Growth

@[expose] public section

/-! # Squared displacement and uniform continuity of the evolving graph -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The disk mean identity for a continuous weak solution of `∆u=1`. -/
theorem circleAverage_poisson_one {u : ℂ → ℝ} {c : ℂ} {r : ℝ} (hr : 0 < r) (cu : Continuous u)
    (hu : WeakLap (ball c r) u (fun _ => 1)) : circleAverage u c r = u c + r^2/4 := by
  let q (z : ℂ) := (c.re-z.re)^2
  have cq : ContDiff ℝ 2 q := (contDiff_const.sub Complex.reCLM.contDiff).pow 2
  have hq : Δ q = fun _ => 2 := by
    funext y
    exact (laplacian_const_sub_comp (k := fun z : ℂ => z.re^2) (Complex.reCLM.contDiff.pow 2) c y).trans
      (laplacian_re_sq _)
  have wq := weakLap_of_contDiffAt (U := ball c r) isOpen_ball.measurableSet (fun _ _ => cq.contDiffAt)
  rw [hq] at wq
  have hw : WeakLap (ball c r) ((2 : ℝ) • u - q) 0 := by
    have H := (hu.smul 2).sub wq (cu.const_smul (2:ℝ)).locallyIntegrable cq.continuous.locallyIntegrable
      ((continuous_const (y := (1:ℝ))).const_smul (2:ℝ)).locallyIntegrable continuous_const.locallyIntegrable
    simpa [Pi.smul_def] using H
  have c2 := (cu.const_smul (2:ℝ)).sub cq.continuous
  have hHar := harmonic_of_weakLap_zero isOpen_ball c2.continuousOn hw
  have hmean := HarmonicContOnCl.circleAverage_eq (R := r) (f := (2:ℝ) • u - q) (by
    rw [abs_of_pos hr]; exact ⟨hHar,c2.continuousOn⟩)
  have cphi : Continuous (fun z : ℂ => ((z-c)^2).re) := by fun_prop
  have hphi : HarmonicOnNhd (fun z : ℂ => ((z-c)^2).re) (closedBall c |r|) := fun z _ =>
    (show AnalyticAt ℂ (fun z : ℂ => (z-c)^2) z by fun_prop).harmonicAt_re
  have hqA : circleAverage q c r = r^2/2 := by
    have hEq : EqOn (fun z => 2*q z) (fun z : ℂ => r^2+((z-c)^2).re) (sphere c |r|) := by
      intro z hz
      have he : Complex.normSq (z-c) = r^2 := by rw [Complex.normSq_eq_norm_sq,← dist_eq_norm,mem_sphere.mp hz,sq_abs]
      simp only [q,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,pow_two,Complex.mul_re] at he ⊢
      linarith
    have H := circleAverage_congr_sphere hEq
    change circleAverage (fun z => (2:ℝ) • q z) c r = _ at H
    rw [circleAverage_fun_smul,circleAverage_fun_add continuous_const.continuousOn.circleIntegrable'
      cphi.continuousOn.circleIntegrable',circleAverage_const,HarmonicOnNhd.circleAverage_eq hphi] at H
    simp only [smul_eq_mul,sub_self,zero_pow (by decide : 2 ≠ 0), Complex.zero_re,add_zero] at H
    linarith
  rw [circleAverage_sub (cu.const_smul (2:ℝ)).continuousOn.circleIntegrable'
    cq.continuous.continuousOn.circleIntegrable', circleAverage_smul,hqA] at hmean
  change 2 * circleAverage u c r - r^2/2 = 2*u c-(c.re-c.re)^2 at hmean
  linarith

/-- Euclidean support function of the Lipschitz cone. -/
theorem weighted_components (L : ℝ≥0) (z : ℂ) :
    (L:ℝ)*|z.re| + |z.im| ≤ Real.sqrt (1 + (L:ℝ)^2) * ‖z‖ := by
  have he := Complex.sq_norm z
  rw [Complex.normSq_apply] at he
  have h := sq_nonneg ((L:ℝ)*|z.im| - |z.re|)
  have hr := Real.sq_sqrt (show 0 ≤ 1+(L : ℝ)^2 by positivity)
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,hr,he]
  nlinarith [sq_abs z.im,sq_abs z.re, sq_nonneg ((L:ℝ)*|z.im| - |z.re|),
    congrArg (fun x : ℝ => (L:ℝ)^2*x) (sq_abs z.im),congrArg (fun x : ℝ => (L:ℝ)^2*x) (sq_abs z.re)]

/-- The intermediate disk and its exact radius. On its circle all points lie
in the upward cone of the initial graph point. -/
theorem gap_disk {a b : ℝ → ℝ} {L : ℝ≥0} (ha : LipschitzWith L a) (hb : LipschitzWith L b)
    {x : ℝ} (hd : a x < b x) : let d := b x-a x
    let r := d / (2*Real.sqrt (1+(L:ℝ)^2))
    let c : ℂ := ⟨x,(a x+b x)/2⟩
    0 < r ∧ ball c r ⊆ below b \ below a ∧
      ∀ z ∈ closedBall c r, (L:ℝ)*|z.re-x| ≤ z.im-a x := by
  intro d r c
  let K := Real.sqrt (1+(L:ℝ)^2)
  have hK : 0 < K := Real.sqrt_pos.mpr (by positivity)
  have hr : 0 < r := div_pos (sub_pos.mpr hd) (by positivity)
  have hR : K*r = d/2 := by dsimp [r,K]; field_simp [Real.sqrt_ne_zero'.mpr (show 0 < 1+(L:ℝ)^2 by positivity)]
  have H (z : ℂ) : L*|z.re-x| + |z.im-(a x+b x)/2| ≤ K * dist z c := by
    simpa [c,K,dist_eq_norm] using weighted_components L (z-c)
  refine ⟨hr,?_,?_⟩
  · intro z hz
    have h₁ := (H z).trans_lt (mul_lt_mul_of_pos_left (mem_ball.mp hz) hK)
    rw [hR] at h₁
    change _ < (b x - a x)/2 at h₁
    have h₂ := ha.dist_le_mul z.re x
    have h₃ := hb.dist_le_mul z.re x
    rw [Real.dist_eq,Real.dist_eq] at h₂ h₃
    exact ⟨by change z.im < b z.re; linarith [(abs_le.mp h₃).1,le_abs_self (z.im-(a x+b x)/2)],
      fun h => by change z.im < a z.re at h; linarith [(abs_le.mp h₂).2,neg_abs_le (z.im-(a x+b x)/2)]⟩
  · intro z hz
    have h₁ := (H z).trans (mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) hK.le)
    rw [hR] at h₁
    change _ ≤ (b x-a x)/2 at h₁
    linarith [neg_abs_le (z.im-(a x+b x)/2)]

/-- Lower and upper quadratic comparison of the old apex potential and the vertical lift. -/
theorem gap_squared_comparison (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t : ℝ} (ht : 0 < t) (x : ℝ) : let d := S.f t x - S.f 0 x
    d^2/(16*(1+(L:ℝ)^2)) ≤ witness S t (apex (S.f 0) x) ∧
      witness S t (apex (S.f 0) x) ≤ 16*d^2 := by
  intro d
  let a := apex (S.f 0) x
  let b := apex (S.f t) x
  let u := witness S t
  have hb : u b = 0 := le_antisymm (le_of_not_gt fun h => (lt_irrefl (S.f t x)) ((witness_pos_iff S ht b).mp h)) (witness_nonneg S t b)
  have hA := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet
  have hd : 0 ≤ d := sub_nonneg.mpr (graph_mono S le_rfl ht.le x)
  have hdist : dist a b = d := by
    simp [a,b,apex,Complex.dist_eq_re_im,Real.sqrt_sq_eq_abs,abs_of_nonpos (sub_nonpos.mpr (graph_mono S le_rfl ht.le x)),d]
  have high := quadratic_growth_at_zero hA (witness_continuous S t) (witness_nonneg S t) (witness_weak S ht.le) hb a
  rw [hdist] at high
  refine ⟨?_,high⟩
  rcases hd.eq_or_lt with h | h
  · rw [← h]; simp [witness_nonneg]
  let r := d/(2*Real.sqrt (1+(L:ℝ)^2))
  let c : ℂ := ⟨x,(S.f 0 x+S.f t x)/2⟩
  obtain ⟨hr,hold,hsph⟩ := gap_disk hL (graph_lipschitz S hL ht.le) (sub_pos.mp h)
  have hw : WeakLap (ball c r) u (fun _ => 1) := by
    intro φ hφ
    rw [((witness_weak S ht.le).mono (subset_univ (ball c r))) φ hφ]
    exact setIntegral_congr_fun isOpen_ball.measurableSet (fun z hz => by rw [indicator_of_mem (hold hz)])
  have H := circleAverage_poisson_one hr (witness_continuous S t) hw
  have hc : circleAverage u c r ≤ u a := by
    apply circleAverage_mono_on_of_le_circle (witness_continuous S t).continuousOn.circleIntegrable'
    intro z hz
    rw [abs_of_pos hr] at hz
    have hh := hsph z (sphere_subset_closedBall hz)
    have he := witness_cone_mono S hL ht.le (z-a) (by simpa [a,apex] using hh) a
    simpa [u] using he
  have he : d^2/(16*(1+(L:ℝ)^2)) = r^2/4 := by dsimp [r]; rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]; field_simp; ring
  rw [he]
  change circleAverage u c r = u c + r^2/4 at H
  change r^2/4 ≤ u a
  linarith [show 0 ≤ u c from witness_nonneg S t c]

/-- Above the old graph the same gap disk fits between any higher starting
height and the current graph. Below the old graph monotonicity transfers the
lower bound at the old interface. These two global estimates survive rescaling. -/
theorem witness_pointwise_gap_bounds (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (max 0 (S.f t z.re - max (S.f 0 z.re) z.im))^2 / (16*(1+(L:ℝ)^2)) ≤ witness S t z ∧
      witness S t z ≤ 16*(max 0 (S.f t z.re-z.im))^2 := by
  let x := z.re
  let y := max (S.f 0 x) z.im
  let p : ℂ := ⟨x,y⟩
  let u := witness S t
  have hu : u p ≤ u z := by
    have H := witness_cone_mono S hL ht.le (p-z) (by simp [p,x,y]) z
    simpa [u] using H
  have hA := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet
  constructor
  · change (max 0 (S.f t x-y))^2 / _ ≤ _
    rcases le_or_gt (S.f t x) y with hh | hh
    · simp [max_eq_left (sub_nonpos.mpr hh),witness_nonneg]
    rw [max_eq_right (sub_nonneg.mpr hh.le)]
    apply le_trans _ hu
    let g (v : ℝ) := S.f 0 v + (y - S.f 0 x)
    have he : g x = y := by dsimp [g]; ring
    have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun v w => by simpa [g] using hL.dist_le_mul v w
    have hbelow : below (S.f 0) ⊆ below g := by
      intro w hw
      change w.im < S.f 0 w.re + (y-S.f 0 x)
      exact lt_of_lt_of_le hw (le_add_of_nonneg_right (sub_nonneg.mpr (le_max_left _ _)))
    let d := S.f t x-g x
    let r := d/(2*Real.sqrt (1+(L:ℝ)^2))
    let c : ℂ := ⟨x,(g x+S.f t x)/2⟩
    obtain ⟨hr,hold,hsph⟩ := gap_disk hg (graph_lipschitz S hL ht.le) (he ▸ hh)
    have hw : WeakLap (ball c r) u (fun _ => 1) := by
      intro φ hφ
      rw [((witness_weak S ht.le).mono (subset_univ (ball c r))) φ hφ]
      apply setIntegral_congr_fun isOpen_ball.measurableSet
      intro w hw
      have H := hold hw
      change (below (S.f t) \ below (S.f 0)).indicator (fun _ => (1 : ℝ)) w * φ w = 1 * φ w
      rw [indicator_of_mem (show w ∈ below (S.f t) \ below (S.f 0) from ⟨H.1,fun h => H.2 (hbelow h)⟩)]
    have H := circleAverage_poisson_one (r := r) hr (witness_continuous S t) hw
    have hc : circleAverage u c r ≤ u p := by
      apply circleAverage_mono_on_of_le_circle (witness_continuous S t).continuousOn.circleIntegrable'
      intro w hw
      rw [abs_of_pos (show 0 < r from hr)] at hw
      have hh := hsph w (sphere_subset_closedBall hw)
      have hc := witness_cone_mono S hL ht.le (w-p) (by simpa [p,he] using hh) p
      simpa [u] using hc
    change circleAverage u c r = u c + r^2/4 at H
    have eqR : (S.f t x-y)^2/(16*(1+(L:ℝ)^2)) = r^2/4 := by
      dsimp [r,d]; rw [he,div_pow,mul_pow,Real.sq_sqrt (by positivity)]; field_simp; ring
    rw [eqR]
    linarith [show 0 ≤ u c from witness_nonneg S t c]
  · rcases le_or_gt (S.f t x) z.im with hh | hh
    · have hzero := le_of_not_gt (fun hp => hh.not_gt ((witness_pos_iff S ht z).mp hp))
      exact hzero.trans (by positivity)
    · let b := apex (S.f t) x
      have hzero := le_antisymm (le_of_not_gt fun h => (lt_irrefl (S.f t x)) ((witness_pos_iff S ht b).mp h)) (witness_nonneg S t b)
      have high := quadratic_growth_at_zero hA (witness_continuous S t) (witness_nonneg S t) (witness_weak S ht.le) hzero z
      have he : dist z b = S.f t x-z.im := by simp [b,apex,x,Complex.dist_eq_re_im,Real.sqrt_sq_eq_abs,abs_of_neg (sub_neg.mpr hh)]
      rw [he] at high
      simpa [x,max_eq_right (sub_nonneg.mpr hh.le)] using high

/-- A common modulus in time for all spatial points of the moving graph. -/
theorem height_increment_squared (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {H : ℝ} (hH : ∀ x, |S.f 0 x| ≤ H) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    (S.f t x - S.f s x)^2 ≤ 16*(1+(L:ℝ)^2) * ((t-s)*(2*H+(t-s))) := by
  have hn := (abs_nonneg _).trans (hH x)
  rcases hst.eq_or_lt with rfl | hst
  · simp
  have ht := hs.trans_lt hst
  rcases (graph_mono S hs hst.le x).lt_or_eq with h | h
  · let d := S.f t x-S.f s x
    let r := d/(2*Real.sqrt (1+(L:ℝ)^2))
    let c : ℂ := ⟨x,(S.f s x+S.f t x)/2⟩
    let u := witness S t - witness S s
    obtain ⟨hr,hold,hsph⟩ := gap_disk (graph_lipschitz S hL hs) (graph_lipschitz S hL ht.le) h
    have hw : WeakLap (ball c r) u (fun _ => 1) := by
      intro φ hφ
      rw [((increment_weakLap S hs hst.le).mono (subset_univ (ball c r))) φ hφ]
      exact setIntegral_congr_fun isOpen_ball.measurableSet (fun z hz => by rw [indicator_of_mem (hold hz)])
    have cu := (witness_continuous S t).sub (witness_continuous S s)
    have hi := circleAverage_poisson_one hr cu hw
    change circleAverage u c r = u c + r^2/4 at hi
    have hu : 0 ≤ u c := sub_nonneg.mpr (witness_mono S hs hst.le _)
    have hf := (height_flat_bounds S hs hH x).1
    have hpb := pressure_flat_bounds (S.pressure t ht.le) (height_abs_bound S hH ht.le)
    have hub : circleAverage u c r ≤ (t-s)*(2*H+(t-s)) := by
      apply circleAverage_mono_on_of_le_circle cu.continuousOn.circleIntegrable'
      intro z hz
      rw [abs_of_pos hr] at hz
      have hm := hsph z (sphere_subset_closedBall hz)
      have hp := (hpb z).2
      have hb : max 0 (H+t-z.im) ≤ 2*H+(t-s) := max_le (by linarith)
        (by linarith [mul_nonneg L.coe_nonneg (abs_nonneg (z.re-x))])
      exact (pressure_increment_bounds S hs hst z).2.trans (mul_le_mul_of_nonneg_left (hp.trans hb) (sub_nonneg.mpr hst.le))
    have he : d^2/(16*(1+(L:ℝ)^2)) = r^2/4 := by
      dsimp [r]; rw [div_pow,mul_pow,Real.sq_sqrt (by positivity)]; field_simp; ring
    have hh := (div_le_iff₀ (by positivity : 0 < 16*(1+(L:ℝ)^2))).mp (he.trans_le (by linarith : r^2/4 ≤ (t-s)*(2*H+(t-s))))
    simpa [mul_comm] using hh
  · rw [h,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity [sub_nonneg.mpr hst.le]

/-- The nonnegative-time graph is continuous in uniform convergence on the whole real axis. -/
theorem height_time_continuous (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) :
    TendstoUniformly S.f (S.f t) (𝓝[Ici 0] t) := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  let C := 16*(1+(L:ℝ)^2)
  have main (s : ℝ) (hs : 0 ≤ s) (x : ℝ) : dist (S.f t x) (S.f s x)^2 ≤
      C * (|s-t| *(2*H+|s-t|)) := by
    rcases le_or_gt s t with h | h
    · rw [Real.dist_eq,sq_abs,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact height_increment_squared S hL hH hs h x
    · rw [dist_comm,Real.dist_eq,sq_abs,abs_of_pos (sub_pos.mpr h)]
      exact height_increment_squared S hL hH ht h.le x
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  have hlim : Tendsto (fun s : ℝ => C*(|s-t| *(2*H+|s-t|))) (𝓝[Ici 0] t) (𝓝 0) := by
    have hc : Continuous (fun s : ℝ => C*(|s-t| *(2*H+|s-t|))) := by fun_prop
    simpa using hc.continuousAt.continuousWithinAt (s := Ici 0) (x := t) |>.tendsto
  filter_upwards [hlim (Iio_mem_nhds (sq_pos_of_pos hε)), self_mem_nhdsWithin] with s hnear hs x
  have hh := main s hs x
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  exact hh.trans_lt hnear

end Muskat.Proof
