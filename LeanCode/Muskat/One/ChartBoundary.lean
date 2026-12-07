module

public import Muskat.One.ChartLevels

@[expose] public section

/-! The continuous boundary coordinate and exclusion of collapsed boundary arcs. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Function
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.PressureConjugate

variable {g : ℝ → ℝ} {p : ℂ → ℝ} {L : ℝ≥0} (C : PressureConjugate g p L)

theorem exists_trace_coordinate (hg : Continuous g) (hp : IsPressure p (below g))
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) :
    ∃ B : ℝ → ℝ, Continuous B ∧ Monotone B ∧ Surjective B ∧
      (∀ a > 0, ∀ x, |C.levelCoordinate a x - B x| ≤ L * a) ∧
      (∀ z ∈ below g, |(C.G z).re - B z.re| ≤ L * p z) := by
  have he (x : ℝ) : LipschitzOnWith L (fun a => C.levelCoordinate a x) (Ioi 0) := by
    apply LipschitzOnWith.of_dist_le_mul
    intro a ha b hb'
    have h₁ := C.levelHeight_spec hg hp hb x ha
    have h₂ := C.levelHeight_spec hg hp hb x hb'
    have h := C.real_vertical_control hg h₂.1 h₁.1
    rw [h₁.2, h₂.2] at h
    exact h
  choose k hkl hke using (fun x => (he x).extend_real)
  let B (x : ℝ) := k x 0
  have hbnd (a : ℝ) (ha : 0 < a) (x : ℝ) : |C.levelCoordinate a x - B x| ≤ L * a := by
    rw [show C.levelCoordinate a x = k x a from hke x ha]
    simpa [Real.dist_eq, abs_of_pos ha, B] using (hkl x).dist_le_mul a 0
  have hlim : TendstoUniformly (fun a => C.levelCoordinate a) B (𝓝[>] 0) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    have heps : 0 < ε / ((L : ℝ)+1) := div_pos hε (by positivity)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds heps)]
      with a ha ha' x
    change 0 < a at ha
    change a < ε / ((L : ℝ)+1) at ha'
    rw [Real.dist_eq, abs_sub_comm]
    apply (hbnd a ha x).trans_lt
    linarith [(lt_div_iff₀ (by positivity : 0 < (L : ℝ)+1)).mp ha']
  have hc : Continuous B := hlim.continuous (Eventually.frequently
    (eventually_of_mem self_mem_nhdsWithin (fun a ha => C.levelCoordinate_continuous hg hp hb ha)))
  have hm : Monotone B := fun x y hxy =>
    le_of_tendsto_of_tendsto (hlim.tendsto_at x) (hlim.tendsto_at y)
      (eventually_of_mem self_mem_nhdsWithin (fun a ha => (C.levelCoordinate_strictMono hg hp hb ha).monotone hxy))
  have ends := C.ends_of_deep_bound (M := L * 1 + L * (1 + max 0 (H-C.deep))) (u := B) (by
    intro x
    calc
      _ ≤ |B x - C.levelCoordinate 1 x| + |C.levelCoordinate 1 x - C.deepCoordinate x| := abs_sub_le _ _ _
      _ ≤ _ := add_le_add (by rw [abs_sub_comm]; exact hbnd 1 one_pos x)
        (C.levelCoordinate_deep_bound hg hp hb one_pos x))
  refine ⟨B,hc,hm,hc.surjective ends.1 ends.2,hbnd,fun z hz => ?_⟩
  have hpos := hp.2.2.1 z hz
  have spec := C.levelHeight_spec hg hp hb z.re hpos
  have h : levelHeight g p z.re (p z) = z.im :=
    (C.vertical_strictAnti hg hp _).injOn spec.1 hz spec.2
  simpa only [levelCoordinate, h, Complex.eta] using hbnd (p z) hpos z.re

/-- Extends the coordinate by its real trace above the graph. -/
def traceExtension (B : ℝ → ℝ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ below g then C.G z else (B z.re : ℂ)

theorem traceExtension_of_mem {B : ℝ → ℝ} {z : ℂ} (hz : z ∈ below g) :
    C.traceExtension B z = C.G z := by simp [traceExtension, hz]

theorem traceExtension_of_notMem {B : ℝ → ℝ} {z : ℂ} (hz : z ∉ below g) :
    C.traceExtension B z = (B z.re : ℂ) := by simp [traceExtension, hz]

theorem continuous_traceExtension (hg : Continuous g) (hp : IsPressure p (below g))
    {B : ℝ → ℝ} (hc : Continuous B) (herr : ∀ z ∈ below g, |(C.G z).re-B z.re| ≤ L*p z) :
    Continuous (C.traceExtension B) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z ∈ below g
  · exact (C.analytic z hz).continuousAt.congr (eventually_of_mem ((isOpen_below hg).mem_nhds hz)
      (fun y hy => (C.traceExtension_of_mem hy).symm))
  · have him (y : ℂ) : (C.traceExtension B y).im = -p y := by
      by_cases hy : y ∈ below g
      · rw [C.traceExtension_of_mem hy, C.im_eq _ hy]
      · simp [C.traceExtension_of_notMem hy, hp.2.2.2.1 _ hy]
    have hsmall : Tendsto (fun y : ℂ => (L : ℝ)*p y) (𝓝 z) (𝓝 0) := by
      simpa [Pi.mul_def, hp.2.2.2.1 _ hz] using ((continuous_const (y := (L : ℝ))).mul hp.1).continuousAt.tendsto (x := z)
    have hdiff : Tendsto (fun y : ℂ => (C.traceExtension B y).re - B y.re) (𝓝 z) (𝓝 0) := by
      apply squeeze_zero_norm' _ hsmall
      filter_upwards with y
      by_cases hy : y ∈ below g
      · simpa only [C.traceExtension_of_mem hy, Real.norm_eq_abs] using herr y hy
      · simp [C.traceExtension_of_notMem hy, hp.2.2.2.1 _ hy]
    have Hre : Tendsto (fun y => (C.traceExtension B y).re) (𝓝 z) (𝓝 (B z.re)) := by
      simpa only [zero_add, sub_add_cancel, Function.comp_apply] using hdiff.add (hc.comp Complex.continuous_re).continuousAt.tendsto
    have Him : Tendsto (fun y => (C.traceExtension B y).im) (𝓝 z) (𝓝 0) := by
      simpa [him, hp.2.2.2.1 _ hz] using (hp.1.continuousAt (x := z)).tendsto.neg
    have H := Complex.equivRealProdCLM.symm.continuousAt.tendsto.comp (Hre.prodMk_nhds Him)
    change Tendsto (C.traceExtension B) (𝓝 z) (𝓝 (C.traceExtension B z))
    rw [C.traceExtension_of_notMem hz]
    exact H

/-- A boundary arc on which an analytic function vanishes determines its interior
values. The test disk is centered outside the domain. -/
theorem analytic_zero_from_exterior_disk {D : Set ℂ} (hD : IsOpen D) {f : ℂ → ℂ}
    (hc : Continuous f) (hf : DifferentiableOn ℂ f D) {a : ℂ} (ha : a ∉ closure D)
    {r : ℝ} (hr : 0 < r) (hzero : ∀ z ∈ frontier D, z ∈ closedBall a r → f z = 0)
    {z : ℂ} (hz : z ∈ D ∩ ball a r) : f z = 0 := by
  let V := D ∩ ball a r
  have hV : IsOpen V := hD.inter isOpen_ball
  have hcV : closure V ⊆ closure D := closure_mono inter_subset_left
  have hrV : closure V ⊆ closedBall a r :=
    closure_minimal (inter_subset_right.trans ball_subset_closedBall) isClosed_closedBall
  have hn {w : ℂ} (hw : w ∈ closure V) : w-a ≠ 0 :=
    sub_ne_zero.mpr (fun he => ha (he ▸ hcV hw))
  obtain ⟨M,hM⟩ := (isCompact_closedBall a r).bddAbove_image hc.norm.continuousOn
  have hbn (n : ℕ) : ‖f z‖ ≤ M * (‖z-a‖/r)^n := by
    let F (w : ℂ) := f w / (w-a)^n
    have Hc : ContinuousOn F (closure V) := hc.continuousOn.div
      (((continuous_id.sub continuous_const).pow n).continuousOn) (fun w hw => pow_ne_zero _ (hn hw))
    have Hd : DifferentiableOn ℂ F V := (hf.mono inter_subset_left).div
      (show DifferentiableOn ℂ (fun w : ℂ => (w-a)^n) V by fun_prop) (fun w hw => pow_ne_zero _ (hn (subset_closure hw)))
    have H := Complex.norm_le_of_forall_mem_frontier_norm_le (isBounded_ball.subset inter_subset_right)
      (show DiffContOnCl ℂ F V from ⟨Hd,Hc⟩) (C := M/r^n) (fun w hw => ?_) (subset_closure hz)
    · change ‖f z / (z-a)^n‖ ≤ _ at H
      rw [norm_div, norm_pow, div_le_div_iff₀ (pow_pos (norm_pos_iff.mpr (hn (subset_closure hz))) _)
        (pow_pos hr _)] at H
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr n)]
      exact H
    · rcases frontier_inter_subset _ _ hw with h | h
      · have hb := hM (mem_image_of_mem _ (mem_closedBall_self hr.le))
        have hm₀ : 0 ≤ M := (norm_nonneg (f a)).trans hb
        simp [F, hzero _ h.1 (closure_ball_subset_closedBall h.2), div_nonneg hm₀ (pow_nonneg hr.le n)]
      · have he : ‖w-a‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp (frontier_ball_subset_sphere h.2)
        simp only [F, norm_div, norm_pow, he]
        exact div_le_div_of_nonneg_right (hM (mem_image_of_mem _ (hrV (frontier_subset_closure hw))))
          (pow_nonneg hr.le n)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (norm_nonneg (z-a)) hr.le)
    ((div_lt_one hr).mpr (mem_ball_iff_norm.mp hz.2))
  have H := le_of_tendsto_of_tendsto' tendsto_const_nhds (ht.const_mul M) hbn
  simpa using H

theorem strictMono_traceCoordinate (hg : Continuous g) (hp : IsPressure p (below g))
    {B : ℝ → ℝ} (hc : Continuous B) (hm : Monotone B)
    (herr : ∀ z ∈ below g, |(C.G z).re-B z.re| ≤ L*p z) : StrictMono B := by
  intro x y hxy
  apply lt_of_le_of_ne (hm hxy.le)
  intro hcollapse
  let m := (x+y)/2
  let r := (y-x)/4
  have hr : 0 < r := by dsimp [r]; linarith
  let a : ℂ := ⟨m,g m+r/4⟩
  let z : ℂ := ⟨m,g m-r/4⟩
  have ha : a ∉ closure (below g) := by
    rw [closure_below hg]; change ¬ g m + r/4 ≤ g m; linarith
  have hz : z ∈ below g := by change g m-r/4 < g m; linarith
  have hzr : z ∈ ball a r := by
    rw [mem_ball_iff_norm]
    have he : z-a = (-(r/2 : ℝ) : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [z,a] <;> ring
    rw [he]; simpa [abs_of_pos hr] using (half_lt_self hr)
  let f (w : ℂ) := C.traceExtension B w - (B x : ℂ)
  have hc' : Continuous f := (C.continuous_traceExtension hg hp hc herr).sub continuous_const
  have hd : DifferentiableOn ℂ f (below g) := (C.analytic.differentiableOn.sub_const (B x : ℂ)).congr
    (fun w hw => by simp [f, C.traceExtension_of_mem hw])
  have hZ := analytic_zero_from_exterior_disk (isOpen_below hg) hc' hd ha hr (fun w hw hwr => ?_)
    (show z ∈ below g ∩ ball a r from ⟨hz,hzr⟩)
  · have H := congrArg Complex.im hZ
    simp [f, C.traceExtension_of_mem hz, C.im_eq _ hz] at H
    exact (hp.2.2.1 z hz).ne' H
  · have hnot := ((isOpen_below hg).frontier_eq ▸ hw : w ∈ closure (below g) \ below g).2
    have H := (Complex.abs_re_le_norm (w-a)).trans (mem_closedBall_iff_norm.mp hwr)
    change |w.re-m| ≤ r at H
    have h₁ : x ≤ w.re := by dsimp [r,m] at H; linarith [(abs_le.mp H).1]
    have h₂ : w.re ≤ y := by dsimp [r,m] at H; linarith [(abs_le.mp H).2]
    have he := le_antisymm ((hm h₂).trans hcollapse.ge) (hm h₁)
    simp [f, C.traceExtension_of_notMem hnot, he]

end Muskat.Proof.PressureConjugate
