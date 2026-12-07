module

public import Muskat.One.HodographInverse

@[expose] public section

/-! # The uniform gap-scale curvature estimate -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Complex
open scoped ContDiff Laplacian Topology NNReal ComplexConjugate

namespace Muskat.Proof

/-- The second derivative of the height is controlled by Cauchy's estimate for
the reflected inverse, with a constant depending only on the Lipschitz bound. -/
theorem curvature_at_released_point (L : ℝ≥0) : ∃ C > 0, ∀ (S : OneFluid)
    (_ : LipschitzWith L (S.f 0)) {t x : ℝ}, 0 < t → S.f 0 x < S.f t x →
    |deriv (deriv (S.f t)) x| ≤ C / (S.f t x - S.f 0 x) := by
  obtain ⟨b,hb,d,hd,inv⟩ := freeHodograph_inverse_halfdisk L
  let C := 8*(b+d)/d^2
  refine ⟨C, by dsimp [C]; positivity,?_⟩
  intro S hL t x ht hgap
  let g := S.f t
  let gap := g x - S.f 0 x
  let r := d*gap
  let c := apex g x
  let B := ball (x : ℂ) r
  let U := B ∩ {v : ℂ | v.im < 0}
  let W := B ∩ {v : ℂ | v.im ≤ 0}
  have hgap' : 0 < gap := sub_pos.mpr hgap
  have hr : 0 < r := mul_pos hd hgap'
  obtain ⟨F,hFa,hFc,htrace,hbound⟩ := inv S hL ht hgap
  let Q (z : ℂ) := -I*((F z - c) - (z - x))
  have hQ : AnalyticOnNhd ℂ Q U := fun z hz => analyticAt_const.mul
    (((hFa _ hz).sub analyticAt_const).sub (analyticAt_id.sub analyticAt_const))
  have hQC : ContinuousOn Q W := continuousOn_const.mul
    ((hFc.sub continuousOn_const).sub (continuousOn_id.sub continuousOn_const))
  have Qb (y : ℝ) (hy : (y : ℂ) ∈ B) : Q y = ((g y-g x : ℝ) : ℂ) := by
    change -I*((F y - c) - ((y : ℂ) - x)) = _
    rw [htrace y hy]
    apply Complex.ext <;> simp [apex,c,g,Complex.mul_re,Complex.mul_im]
  have hrange (z : ℂ) (hz : z ∈ B) (hi : z.im = 0) : (Q z).im = 0 := by
    have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hi]
    rw [← he, Qb _ (he ▸ hz),Complex.ofReal_im]
  obtain ⟨G,hG,hGe,hGc⟩ := schwarz_reflect_real_formula hQ hQC hrange
  have hnorm (z : ℂ) (hz : z ∈ W) : ‖Q z‖ ≤ (b+d)*gap := by
    have hdist := (hbound z hz)
    change dist (F z) c ≤ b*gap at hdist
    have hd' : dist z (x : ℂ) ≤ r := (mem_ball.mp hz.1).le
    have T := norm_sub_le (F z-c) (z-(x : ℂ))
    simp [Q]
    rw [dist_eq_norm] at hdist hd'
    dsimp [r] at hd'
    linarith
  have hfull (z : ℂ) (hz : z ∈ B) : ‖G z‖ ≤ (b+d)*gap := by
    by_cases h : z.im ≤ 0
    · rw [hGe ⟨hz,h⟩]; exact hnorm _ ⟨hz,h⟩
    · rw [hGc _ (lt_of_not_ge h),RCLike.norm_conj]
      apply hnorm
      refine ⟨?_,by simpa using (lt_of_not_ge h).le⟩
      simpa [B,mem_ball] using (show dist (conj z) (conj (x : ℂ)) < r from (dist_conj_conj z x) ▸ hz)
  have hD := hG.differentiableOn.diffContOnCl_ball (closedBall_subset_ball (show r/2 < r by linarith))
  have hC := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 (half_pos hr) hD
    (fun z hz => hfull z (sphere_subset_ball (by linarith) hz))
  rw [iteratedDeriv_succ,iteratedDeriv_one] at hC
  have hnear : ∀ᶠ y : ℝ in 𝓝 x, (y : ℂ) ∈ B := Complex.continuous_ofReal.continuousAt
    (ball_mem_nhds _ hr)
  have hline : (fun y : ℝ => (G y).re) =ᶠ[𝓝 x] (fun y => g y-g x) := by
    filter_upwards [hnear] with y hy
    rw [hGe ⟨hy,by simp⟩,Qb y hy,Complex.ofReal_re]
  have hdline : (fun y : ℝ => (deriv G (y : ℂ)).re) =ᶠ[𝓝 x] deriv g := by
    filter_upwards [hline.eventually_nhds,hnear] with y hy hb'
    have he := ((hG _ hb').differentiableAt.hasDerivAt.real_of_complex).deriv
    have hh : (fun r : ℝ => (G r).re) =ᶠ[𝓝 y] (fun r => g r - g x) := hy
    rw [← he, hh.deriv_eq,deriv_sub_const]
  have hfinal := hdline.deriv_eq
  rw [((hG _ (mem_ball_self hr)).deriv.differentiableAt.hasDerivAt.real_of_complex).deriv] at hfinal
  change |deriv (deriv g) x| ≤ C/gap
  rw [← hfinal]
  apply (Complex.abs_re_le_norm _).trans (hC.trans _)
  norm_num [Nat.factorial,C,r]
  field_simp
  ring_nf
  rfl

/-- There are constants `c,C>0` depending only on `L` such that the released
graph is analytic and its curvature is bounded by `C/gap` on the entire
closed interval of radius `c*gap` about the released point. -/
theorem gap_scale_curvature (L : ℝ≥0) : ∃ c > 0, ∃ C > 0, ∀ (S : OneFluid)
    (_ : LipschitzWith L (S.f 0)) {t x : ℝ}, 0 < t → S.f 0 x < S.f t x →
      let gap := S.f t x - S.f 0 x
      ∀ y ∈ closedBall x (c*gap), AnalyticAt ℝ (S.f t) y ∧ |deriv (deriv (S.f t)) y| ≤ C/gap := by
  obtain ⟨C,hC,H⟩ := curvature_at_released_point L
  refine ⟨1/(4*(L+1:ℝ)),by positivity,2*C,by positivity,?_⟩
  intro S hL t x ht hgap gap y hy
  have hg := graph_lipschitz S hL ht.le
  have hd : dist y x * (4*(L+1:ℝ)) ≤ gap := by
    apply (le_div_iff₀ (by positivity)).mp
    simpa [div_eq_mul_inv,mul_comm] using (mem_closedBall.mp hy)
  have h1 := (le_abs_self _).trans (show |S.f 0 y-S.f 0 x| ≤ L * dist y x from hL.dist_le_mul y x)
  have h2 := (neg_abs_le (S.f t y-S.f t x)).trans' (neg_le_neg (hg.dist_le_mul y x))
  have hnear : gap ≤ 2*(S.f t y-S.f 0 y) := by
    change -(L*dist y x) ≤ S.f t y-S.f t x at h2
    change dist y x * _ ≤ S.f t x - S.f 0 x at hd
    dsimp [gap]
    linarith [dist_nonneg (x := y) (y := x)]
  have hG : 0 < gap := sub_pos.mpr hgap
  have hG' : 0 < S.f t y-S.f 0 y := by linarith
  refine ⟨released_analytic S ht (sub_pos.mp hG'),(H S hL ht (sub_pos.mp hG')).trans ?_⟩
  apply (div_le_div_iff₀ hG' hG).mpr
  nlinarith [mul_le_mul_of_nonneg_left hnear hC.le]

end Muskat.Proof
