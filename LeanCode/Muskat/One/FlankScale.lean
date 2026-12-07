module

public import Muskat.One.GapCurvature
public import Muskat.One.FlatProfile
public import Muskat.One.RigidityAlgebra
public import Muskat.One.BlowupCompact

@[expose] public section

/-! # Varying-center blow-ups and recovery of actual flank derivatives -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The selected horizontal flank. -/
def flank (left : Bool) (x : ℝ) : Set ℝ := if left then Iio x else Ioi x

theorem flank_ne {left : Bool} {x y : ℝ} (h : y ∈ flank left x) : y ≠ x := by
  cases left <;> simp [flank] at h <;> grind

theorem flank_shift {left : Bool} {x y z : ℝ} (h : y ∈ flank left x) (hb : |z-y| < |y-x|) : z ∈ flank left x := by
  cases left <;> simp only [flank, Bool.false_eq_true,if_false,if_true,mem_Ioi,mem_Iio] at h ⊢
  · rw [abs_of_pos (sub_pos.mpr h)] at hb
    linarith [(abs_lt.mp hb).1]
  · rw [abs_of_neg (sub_neg.mpr h)] at hb
    linarith [(abs_lt.mp hb).2]

/-- Farther from the corner than the rescaling radius, all bounded pieces of the
old graph converge to the affine graph of the chosen tangent slope. -/
theorem flank_secant_limit {g : ℝ → ℝ} {left : Bool} {x m : ℝ} (hgd : ∀ᶠ z in 𝓝[flank left x] x, DifferentiableAt ℝ g z)
    (hg : Tendsto (deriv g) (𝓝[flank left x] x) (𝓝 m))
    {p r : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[flank left x] x)) (hpos : ∀ n, 0 < r n)
    (hsmall : Tendsto (fun n => r n/|p n-x|) atTop (𝓝 0)) (v : ℝ) :
    Tendsto (fun n => (g (p n+r n*v)-g (p n))/r n) atTop (𝓝 (m*v)) := by
  have hpx : Tendsto p atTop (𝓝 x) := hp.mono_right nhdsWithin_le_nhds
  have hps : ∀ᶠ n in atTop, p n ∈ flank left x := hp self_mem_nhdsWithin
  have ha : Tendsto (fun n => |p n-x|) atTop (𝓝 0) := by simpa using (hpx.sub_const x).abs
  have hr : Tendsto r atTop (𝓝 0) := by
    have H := hsmall.mul ha
    have h' : Tendsto (fun n => r n/|p n-x| * |p n-x|) atTop (𝓝 0) := by simpa only [zero_mul] using H
    apply h'.congr'
    filter_upwards [hps] with n hn using div_mul_cancel₀ _ (abs_ne_zero.mpr (sub_ne_zero.mpr (flank_ne hn)))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let E := ε/(2*(|v|+1))
  have hE : 0 < E := div_pos hε (by positivity)
  have hcond := hgd.and (Metric.tendsto_nhds.mp hg E hE)
  obtain ⟨δ,hδ,hh⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp hcond
  have hr' : Tendsto (fun n => r n*|v|) atTop (𝓝 0) := by simpa using hr.mul_const |v|
  have hs' : Tendsto (fun n => r n/|p n-x| * |v|) atTop (𝓝 0) := by simpa using hsmall.mul_const |v|
  have hlim := hpx (ball_mem_nhds _ (half_pos hδ))
  filter_upwards [hps,hlim,hr' (Iio_mem_nhds (half_pos hδ)), hs' (Iio_mem_nhds zero_lt_one)] with n hn hnδ hnr hns
  have hne := abs_pos.mpr (sub_ne_zero.mpr (flank_ne hn))
  have hns' : r n*|v| < |p n-x| := by
    change r n/|p n-x| * |v| < 1 at hns
    rwa [div_mul_eq_mul_div,div_lt_one hne] at hns
  let K := uIcc (p n) (p n+r n*v)
  have localH (z : ℝ) (hz : z ∈ K) : DifferentiableAt ℝ g z ∧ |deriv g z-m| < E := by
    have he : |z-p n| ≤ r n*|v| := by
      have H := abs_sub_left_of_mem_uIcc hz
      simpa [abs_mul,abs_of_pos (hpos n)] using H
    have h₁ := flank_shift hn (he.trans_lt hns')
    have h₂ : z ∈ ball x δ := by
      have H := dist_triangle z (p n) x
      rw [Real.dist_eq z (p n)] at H
      exact mem_ball.mpr (by linarith [mem_ball.mp hnδ,show r n*|v| < δ/2 from hnr])
    exact hh ⟨h₂,h₁⟩
  let f (z : ℝ) := g z-m*z
  have hf (z : ℝ) (hz : z ∈ K) : HasDerivAt f (deriv g z-m) z := by
    simpa [f,Pi.sub_def] using (localH z hz).1.hasDerivAt.sub ((hasDerivAt_id z).const_mul m)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hf z hz).differentiableAt)
    (fun z hz => (hf z hz).deriv ▸ (localH z hz).2.le) (convex_uIcc ..) left_mem_uIcc right_mem_uIcc
  change |(g (p n+r n*v)-m*(p n+r n*v))-(g (p n)-m*p n)| ≤ E*|(p n+r n*v)-p n| at H
  rw [add_sub_cancel_left,abs_mul,abs_of_pos (hpos n)] at H
  rw [Real.dist_eq,div_sub' (hpos n).ne',abs_div,abs_of_pos (hpos n),div_lt_iff₀ (hpos n)]
  have hE' : E*(2*(|v|+1))=ε := div_mul_cancel₀ _ (by positivity)
  have hsmall' : E*|v| < ε := by nlinarith [mul_nonneg hE.le (abs_nonneg v)]
  have he : g (p n+r n*v)-g (p n)-r n*(m*v) = (g (p n+r n*v)-m*(p n+r n*v))-(g (p n)-m*p n) := by ring
  rw [he]
  linarith [mul_lt_mul_of_pos_right hsmall' (hpos n)]

theorem rescaleGraph_deriv {g : ℝ → ℝ} (c : ℂ) {r x : ℝ} (hr : 0 < r)
    (hg : DifferentiableAt ℝ g (c.re+r*x)) : HasDerivAt (rescaleGraph g c r) (deriv g (c.re+r*x)) x := by
  have hd : HasDerivAt (fun y : ℝ => c.re+r*y) r x := by simpa using (((hasDerivAt_id x).const_mul r).const_add c.re)
  change HasDerivAt (fun y : ℝ => (g (c.re+r*y)-c.im)/r) _ x
  simpa [Pi.sub_def,Function.comp_def,hr.ne'] using ((hg.hasDerivAt.comp (h := fun y : ℝ => c.re+r*y) x hd).sub_const c.im).div_const r

theorem rescaleGraph_second {g : ℝ → ℝ} (c : ℂ) {r x : ℝ} (hr : 0 < r)
    (hg : AnalyticAt ℝ g (c.re+r*x)) : deriv (deriv (rescaleGraph g c r)) x = r*deriv (deriv g) (c.re+r*x) := by
  have hd : HasDerivAt (fun y : ℝ => c.re+r*y) r x := by simpa using (((hasDerivAt_id x).const_mul r).const_add c.re)
  have he : deriv (rescaleGraph g c r) =ᶠ[𝓝 x] fun y => deriv g (c.re+r*y) := by
    filter_upwards [hd.continuousAt hg.eventually_analyticAt] with y hy
    exact (rescaleGraph_deriv c hr (show AnalyticAt ℝ g (c.re+r*y) from hy).differentiableAt).deriv
  rw [he.deriv_eq]
  simpa [Function.comp_def,mul_comm] using (hg.deriv.differentiableAt.hasDerivAt.comp (h := fun y : ℝ => c.re+r*y) x hd).deriv

/-- At each positive sequence of times, displacement scales which are small
relative to distance from the apex force the original actual graph derivatives
to converge along a subsequence to the initial flank slope. -/
theorem flank_derivative_subsequence (S : Muskat.OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {left : Bool} {x m : ℝ} (hgd : ∀ᶠ z in 𝓝[flank left x] x, DifferentiableAt ℝ (S.f 0) z)
    (hg : Tendsto (deriv (S.f 0)) (𝓝[flank left x] x) (𝓝 m))
    {p τ : ℕ → ℝ} (hp : Tendsto p atTop (𝓝[flank left x] x)) (hτ : ∀ n, 0 < τ n)
    (hgap : ∀ n, S.f 0 (p n) < S.f (τ n) (p n))
    (hs : Tendsto (fun n => (S.f (τ n) (p n)-S.f 0 (p n))/|p n-x|) atTop (𝓝 0)) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ Tendsto (fun n => deriv (S.f (τ (σ n))) (p (σ n))) atTop (𝓝 m) := by
  let r (n : ℕ) := S.f (τ n) (p n)-S.f 0 (p n)
  have hr n : 0 < r n := sub_pos.mpr (hgap n)
  let c (n : ℕ) := apex (S.f (τ n)) (p n)
  let N (n : ℕ) := (OneFluid.profile S hL (hτ n)).rescale (c n) (hr n)
  have i0 n : (N n).initial 0 = -1 := by
    change (S.f 0 (p n+r n*0)-S.f (τ n) (p n))/r n = -1
    have H := (hr n).ne'
    rw [mul_zero,add_zero,div_eq_iff H]; dsimp [r]; ring
  have c0 n : (N n).current 0 = 0 := by simp [N,c,OneFluid.profile,GraphObstacle.rescale,rescaleGraph,apex]
  obtain ⟨Q,σ,hσ,hI,hC,_,_⟩ := GraphObstacle.compactness N (M := 1) (by simp [i0]) (by simp [c0])
  have eval {u : ℕ → ℝ → ℝ} {v : ℝ → ℝ} (h : TendstoLocallyUniformly u v atTop) (x : ℝ) :
      Tendsto (fun n => u n x) atTop (𝓝 (v x)) := (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ x)
  have hi : Q.initial = fun y => -1+m*y := by
    funext y
    apply tendsto_nhds_unique (eval hI y)
    have he := ((flank_secant_limit hgd hg hp hr hs y).sub_const 1).comp hσ.tendsto_atTop
    apply (show Tendsto (fun n => (S.f 0 (p (σ n)+r (σ n)*y)-S.f 0 (p (σ n)))/r (σ n)-1) atTop (𝓝 (-1+m*y)) by
      simpa [Function.comp_def,sub_eq_add_neg,add_comm] using he).congr'
    filter_upwards with n
    change _ = (S.f 0 (p (σ n)+r (σ n)*y)-S.f (τ (σ n)) (p (σ n)))/r (σ n)
    field_simp [(hr (σ n)).ne']; dsimp [r]; ring
  have hz : Q.current 0 = 0 := tendsto_nhds_unique (eval hC 0) (by simp [c0])
  have hc := flat_profile_graph Q hi
  rw [hz] at hc
  obtain ⟨b,hb,M,hM,hcurv⟩ := gap_scale_curvature L
  let f (n : ℕ) := (N (σ n)).current
  have hres (n : ℕ) : f n = rescaleGraph (S.f (τ (σ n))) (c (σ n)) (r (σ n)) := rfl
  have hbounds (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-b) b) : AnalyticAt ℝ (f n) y ∧ |deriv (deriv (f n)) y| ≤ M := by
    let j := σ n
    have hin : p j+r j*y ∈ closedBall (p j) (b*r j) := by
      rw [mem_closedBall,Real.dist_eq,add_sub_cancel_left,abs_mul,abs_of_pos (hr j)]
      exact (mul_le_mul_of_nonneg_left (abs_lt.mpr hy).le (hr j).le).trans_eq (mul_comm ..)
    obtain ⟨hh,hhd⟩ := hcurv S hL (hτ j) (hgap j) _ hin
    change AnalyticAt ℝ (rescaleGraph (S.f (τ j)) (c j) (r j)) y ∧ _
    refine ⟨((hh.comp (f := fun a => p j+r j*a) (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).sub analyticAt_const).div_const,?_⟩
    rw [hres,rescaleGraph_second (c j) (hr j) hh,abs_mul,abs_of_pos (hr j)]
    change r j * |deriv (deriv (S.f (τ j))) (p j+r j*y)| ≤ M
    linarith [(le_div_iff₀ (hr j)).mp hhd]
  have hE := slope_recovery (f := f) (b := 0) (m := m) hb hM.le
    (fun n y hy => (hbounds n y hy).1.contDiffAt.contDiffWithinAt)
    (fun n y hy => (hbounds n y hy).2) (fun y _ => by simpa [f,hc] using eval hC y)
  refine ⟨σ,hσ,hE.congr' ?_⟩
  filter_upwards with n
  rw [hres,(rescaleGraph_deriv (c (σ n)) (hr (σ n)) (by simpa [c,apex] using (released_analytic S (hτ _) (hgap (σ n))).differentiableAt)).deriv]
  simp [c,apex]

end Muskat.Proof
