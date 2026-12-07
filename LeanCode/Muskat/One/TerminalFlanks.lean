module

public import Muskat.One.UniformFlanks
public import Muskat.One.BlowupLimits

@[expose] public section

/-! # Actual derivatives at a nondegenerate terminal cone -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem eventually_slope_recovery {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {a M b m : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M)
    (hc : ∀ᶠ i in l, ∀ x ∈ Ioo (-a) a, AnalyticAt ℝ (f i) x ∧ |deriv (deriv (f i)) x| ≤ M)
    (ht : ∀ x ∈ Ioo (-a) a, Tendsto (fun i => f i x) l (𝓝 (b+m*x))) :
    Tendsto (fun i => deriv (f i) 0) l (𝓝 m) := by
  classical
  let p (i : ι) := ∀ x ∈ Ioo (-a) a, AnalyticAt ℝ (f i) x ∧ |deriv (deriv (f i)) x| ≤ M
  let F (i : ι) := if p i then f i else (fun x => b+m*x)
  have he : ∀ᶠ i in l, F i = f i := hc.mono (fun i hi => if_pos hi)
  have hd : ∀ i x, x ∈ Ioo (-a) a → AnalyticAt ℝ (F i) x ∧ |deriv (deriv (F i)) x| ≤ M := by
    intro i x hx
    by_cases h : p i
    · simpa [F,h] using h x hx
    · simp [F,h,deriv_const_add,deriv_const_mul,hM]
      fun_prop
  have H := slope_recovery (f := F) ha hM (fun i x hx => (hd i x hx).1.contDiffAt.contDiffWithinAt)
    (fun i x hx => (hd i x hx).2) (fun x hx => (ht x hx).congr' (he.mono (fun _ hh => congrFun hh.symm x)))
  exact H.congr' (he.mono fun _ hh => by rw [hh])

theorem loc_at {ι : Type*} {l : Filter ι} {u : ι → ℝ → ℝ} {v : ℝ → ℝ}
    (h : TendstoLocallyUniformly u v l) (y : ℝ) : Tendsto (fun n => u n y) l (𝓝 (v y)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ y)

/-- On any ray where the new cone separates strictly from the initial cone, its
actual physical flank derivatives converge to the new cone slope. -/
theorem slope_of_released_cone (S : Muskat.OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t x sL sR nL nR : ℝ} (ht : 0 < t) (left : Bool)
    (hi : TendstoLocallyUniformly (fun r => rescaleGraph (S.f 0) (apex (S.f 0) x) r) (tangentGraph sL sR) (𝓝[>] 0))
    (hh : TendstoLocallyUniformly (fun r => rescaleGraph (S.f t) (apex (S.f 0) x) r) (tangentGraph nL nR) (𝓝[>] 0))
    (hgap : if left then nL < sL else sR < nR) : SlopesApproach S.f {t} (𝓝[flank left x] x) (if left then nL else nR) := by
  let e : ℝ := if left then -1 else 1
  let n := if left then nL else nR
  let m := if left then sL else sR
  let d := e*(n-m)
  have hd : 0 < d := by cases left <;> simp [e,d,n,m] at hgap ⊢ <;> linarith
  have iteVal (b c : ℝ) : tangentGraph b c e = (if left then b else c)*e := by cases left <;> simp [e,tangentGraph]
  let C := apex (S.f 0) x
  let p (r : ℝ) := x+r*e
  let gap (r : ℝ) := S.f t (p r)-S.f 0 (p r)
  have hlim : Tendsto (fun r => gap r/r) (𝓝[>] 0) (𝓝 d) := by
    have H := (loc_at hh e).sub (loc_at hi e)
    have eq : tangentGraph nL nR e - tangentGraph sL sR e = d := by
      rw [iteVal,iteVal]; change n*e-m*e = e*(n-m); ring
    rw [eq] at H
    apply H.congr' (Eventually.of_forall (fun r => ?_))
    dsimp [rescaleGraph,apex,gap,p]
    ring
  have hsep : ∀ᶠ r in 𝓝[>] (0:ℝ), d/2*r < gap r := by
    filter_upwards [self_mem_nhdsWithin,hlim (Ioi_mem_nhds (half_lt_self hd))] with r hr hs
    exact (lt_div_iff₀ (show 0<r from hr)).mp hs
  obtain ⟨b,hb,M,hM,hcurv⟩ := gap_scale_curvature L
  let a := min (1/2) (b*(d/2))
  have ha : 0 < a := lt_min (by norm_num) (mul_pos hb (half_pos hd))
  let f (r y : ℝ) := rescaleGraph (S.f t) C r (e+y)
  have hder : Tendsto (fun r => deriv (f r) 0) (𝓝[>] 0) (𝓝 n) := by
    apply eventually_slope_recovery (a := a) (M := 2*M/d) (b := n*e) ha (by positivity)
    · filter_upwards [hsep,self_mem_nhdsWithin] with r hs hr y hy
      have hr' : 0 < r := hr
      have hpos : 0 < gap r := (mul_pos (half_pos hd) hr').trans hs
      let z := p r+r*y
      have heq : z = C.re+r*(e+y) := by dsimp [z,p,C,apex]; ring
      have hz : z ∈ closedBall (p r) (b*gap r) := by
        rw [mem_closedBall,Real.dist_eq,show z-p r = r*y by dsimp [z];ring,abs_mul,abs_of_pos hr']
        have h₁ := (abs_lt.mpr hy).le.trans (min_le_right _ _)
        nlinarith [mul_le_mul_of_nonneg_left h₁ hr'.le,mul_le_mul_of_nonneg_left hs.le hb.le]
      obtain ⟨Hz,Hd⟩ := hcurv S hL ht (sub_pos.mp hpos) z hz
      have hg : AnalyticAt ℝ (rescaleGraph (S.f t) C r) (e+y) :=
        ((heq ▸ Hz).comp (f := fun q => C.re+r*q) (analyticAt_const.add (analyticAt_const.mul analyticAt_id))).sub analyticAt_const |>.div_const
      refine ⟨hg.comp (f := fun y : ℝ => e+y) (analyticAt_const.add analyticAt_id),?_⟩
      have hf : deriv (f r) = fun v => deriv (rescaleGraph (S.f t) C r) (v+e) := by
        have eF : f r = fun v => rescaleGraph (S.f t) C r (v+e) := funext (fun v => congrArg (rescaleGraph (S.f t) C r) (add_comm e v))
        rw [eF]; exact funext (fun v => deriv_comp_add_const _ _ _)
      rw [hf,deriv_comp_add_const,add_comm y e,rescaleGraph_second C hr' (heq ▸ Hz),abs_mul,abs_of_pos hr']
      rw [← heq]
      have h₁ := (le_div_iff₀ hpos).mp Hd
      apply (le_div_iff₀ hd).mpr
      nlinarith [mul_le_mul_of_nonneg_left hs.le (abs_nonneg (deriv (deriv (S.f t)) z))]
    · intro y hy
      have h := (loc_at hh (e+y))
      have hya := (abs_lt.mpr hy).trans_le (min_le_left _ _)
      have heq : tangentGraph nL nR (e+y) = n*e+n*y := by
        cases left
        · have hs : ¬(1+y ≤ 0) := by linarith [neg_abs_le y]
          simp only [tangentGraph,e,n,Bool.false_eq_true,if_false,hs]; ring
        · have hs : -1+y ≤ 0 := by linarith [le_abs_self y]
          simp only [tangentGraph,e,n,if_true,hs]; ring
      simpa only [f,C,heq] using h
  have hnear : ∀ᶠ r in 𝓝[>] (0:ℝ), HasDerivAt (S.f t) (deriv (f r) 0) (p r) := by
    filter_upwards [hsep,self_mem_nhdsWithin] with r hsep hr
    have hr' : 0 < r := hr
    have hpos : 0 < gap r := (mul_pos (half_pos hd) hr').trans hsep
    have ha := (released_analytic S ht (sub_pos.mp hpos)).differentiableAt
    have hd := rescaleGraph_deriv C hr' (x := e) ha
    have hf : HasDerivAt (f r) (deriv (S.f t) (p r)) 0 := by
      have hd' : HasDerivAt (rescaleGraph (S.f t) C r) (deriv (S.f t) (p r)) (e+0) := by simpa [p,C,apex] using hd
      simpa only [f,Function.comp_def,mul_one] using hd'.comp (h := fun w : ℝ => e+w) 0 ((hasDerivAt_id (0:ℝ)).const_add e)
    rw [hf.deriv]; exact ha.hasDerivAt
  intro ε hε
  have htend : Tendsto (fun y : ℝ => |y-x|) (𝓝[flank left x] x) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (((continuous_id.sub continuous_const).abs : Continuous (fun y : ℝ => |y-x|)).continuousAt (x := x)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with y hy using abs_pos.mpr (sub_ne_zero.mpr (flank_ne hy))
  filter_upwards [htend hnear,htend (Metric.tendsto_nhds.mp hder ε hε),self_mem_nhdsWithin] with y hy hy' hs τ hτ
  have hxy : p |y-x| = y := by
    cases left
    · have h : x < y := hs
      simp [p,e,abs_of_pos (sub_pos.mpr h)]
    · have h : y < x := hs
      simp [p,e,abs_of_neg (sub_neg.mpr h)]
  have hτ' : τ = t := hτ
  change HasDerivAt (S.f t) (deriv (f |y-x|) 0) (p |y-x|) at hy
  rw [hxy] at hy
  rw [hτ']
  exact ⟨_,hy,hy'⟩

end Muskat.Proof
