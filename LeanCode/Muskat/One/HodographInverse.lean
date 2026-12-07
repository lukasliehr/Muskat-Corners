module

public import Muskat.Analysis.CompactInverse
public import Muskat.One.HodographCollar

@[expose] public section

/-! # A uniformly sized inverse disk for the boundary coordinate -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem dist_apex_le {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (y x : ℝ) :
    dist (apex g y) (apex g x) ≤ (L+1:ℝ)*|y-x| := by
  have h := Complex.norm_le_abs_re_add_abs_im (apex g y - apex g x)
  rw [← dist_eq_norm, Complex.sub_re,Complex.sub_im] at h
  have hd := hg.dist_le_mul y x
  rw [Real.dist_eq,Real.dist_eq] at hd
  change dist (apex g y) (apex g x) ≤ _ + |g y-g x| at h
  change dist (apex g y) (apex g x) ≤ |y-x| + |g y-g x| at h
  linarith

/-- Along each vertical segment, the imaginary coordinate descends at speed at
least `m` while horizontal drift is controlled by `M`. -/
theorem vertical_hodograph_bounds {g : ℝ → ℝ} {H : ℂ → ℂ} {m M : ℝ}
    (hc : Continuous H) (htrace : ∀ x : ℝ, H (apex g x) = (x : ℂ))
    (z : ℂ) (hz : z.im ≤ g z.re)
    (hseg : ∀ y ∈ Ioo z.im (g z.re), let w := vertical z.re y
      AnalyticAt ℂ H w ∧ m ≤ (deriv H w).re ∧ ‖deriv H w‖ ≤ M) :
    m * (g z.re-z.im) ≤ -(H z).im ∧ |(H z).re-z.re| ≤ M * (g z.re-z.im) := by
  rcases hz.lt_or_eq with hz | hz
  · let f := H ∘ vertical z.re
    have hv (y : ℝ) (hy : y ∈ Ioo z.im (g z.re)) : HasDerivAt f
        (Complex.I * deriv H (vertical z.re y)) y :=
      ((hseg y hy).1.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y
        (vertical_deriv _ _)
    have cv : Continuous f := hc.comp (continuous_iff_continuousAt.mpr fun _ => (vertical_deriv _ _).continuousAt)
    have he : f (g z.re) = (z.re : ℂ) := htrace z.re
    have him (y : ℝ) (hy : y ∈ Ioo z.im (g z.re)) := Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hv y hy)
    have hre (y : ℝ) (hy : y ∈ Ioo z.im (g z.re)) := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hv y hy)
    obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope (fun a => (f a).im) _ hz
      (Complex.continuous_im.comp cv).continuousOn him
    obtain ⟨b,hb,hr⟩ := exists_hasDerivAt_eq_slope (fun a => (f a).re) _ hz
      (Complex.continuous_re.comp cv).continuousOn hre
    simp only [Complex.imCLM_apply,Complex.I_mul_im,he,Complex.ofReal_im,zero_sub] at hd
    simp only [Complex.reCLM_apply,Complex.I_mul_re,he,Complex.ofReal_re] at hr
    have d := sub_pos.mpr hz
    have hh := (le_div_iff₀ d).mp ((hseg y hy).2.1.trans_eq hd)
    have H := congrArg abs ((eq_div_iff d.ne').mp hr)
    rw [abs_mul,abs_neg,abs_of_pos d,abs_sub_comm] at H
    exact ⟨hh,H ▸ mul_le_mul_of_nonneg_right ((Complex.abs_im_le_norm _).trans (hseg b hb).2.2) d.le⟩
  · have eq : z = apex g z.re := Complex.ext rfl hz
    have H := (congrArg H eq).trans (htrace _)
    simp [H,hz]

/-- The locally holomorphic inverse on a uniform half-disk. The size of the
image and the radius are given explicitly so Cauchy's estimates apply. -/
theorem freeHodograph_inverse_halfdisk (L : ℝ≥0) :
    ∃ b > 0, ∃ d > 0, ∀ (S : OneFluid) (_ : LipschitzWith L (S.f 0))
      {t x : ℝ}, 0 < t → S.f 0 x < S.f t x → let gap := S.f t x-S.f 0 x
      let B := ball (x : ℂ) (d*gap)
      ∃ F : ℂ → ℂ, AnalyticOnNhd ℂ F (B ∩ {v | v.im < 0}) ∧
        ContinuousOn F (B ∩ {v | v.im ≤ 0}) ∧
        (∀ y : ℝ, (y : ℂ) ∈ B → F y = apex (S.f t) y) ∧
        ∀ v ∈ B ∩ {v | v.im ≤ 0}, dist (F v) (apex (S.f t) x) ≤ b*gap := by
  obtain ⟨η,hη,m,hm,M,hM,hw⟩ := freeHodograph_collar L
  let K := (L:ℝ)+1
  let A := K*(M/m+1)+1/m
  let b := η/(2*(K+1))
  let d := b/(2*A)
  have hK : 0 < K := by dsimp [K]; positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨b,hb,d,hd,?_⟩
  intro S hL t x ht hgap gap B
  let g := S.f t
  let c := apex g x
  let H := freeHodograph S t
  let D := below g
  let P := closure D ∩ closedBall c (b*gap)
  let V := B ∩ {v : ℂ | v.im < 0}
  let W := B ∩ {v : ℂ | v.im ≤ 0}
  have hg := graph_lipschitz S hL ht.le
  have hgap' : 0 < gap := sub_pos.mpr hgap
  have bId : b * (2*(K+1)) = η := div_mul_cancel₀ _ (by positivity)
  have dId : d * (2*A) = b := div_mul_cancel₀ _ (by positivity)
  have hbr : b*(K+1) ≤ η := by nlinarith [mul_pos hb (by positivity : 0 < K+1)]
  have rsmall : b ≤ η := by nlinarith [mul_nonneg hb.le hK.le]
  have dsmall : d*K ≤ b := by
    have H1 : K ≤ A := by dsimp [A]; nlinarith [mul_nonneg hK.le (div_nonneg hM.le hm.le), one_div_pos.mpr hm]
    nlinarith [mul_le_mul_of_nonneg_left H1 hd.le]
  have hdist {z : ℂ} (hz : z ∈ P) : dist z c ≤ b*gap := hz.2
  have hpcl {z : ℂ} (hz : z ∈ P) : z.im ≤ g z.re := by
    have H := hz.1
    rwa [closure_below hg.continuous] at H
  have hor (z : ℂ) : |z.re-x| ≤ dist z c := by simpa [c,apex,dist_eq_norm] using (z-c).abs_re_le_norm
  have cH : Continuous H := freeHodograph_continuous S ht
  have htrace (y : ℝ) : H (apex g y) = (y : ℂ) := freeHodograph_on_top S ht y
  have bd {z : ℂ} (hz : z ∈ P) := by
    apply vertical_hodograph_bounds cH htrace z (hpcl hz) (m := m) (M := M)
    intro y hy
    have hdep := graph_depth_dist hg z c
    change |(g z.re-z.im)-(g x-g x)| ≤ K*dist z c at hdep
    simp only [sub_self,sub_zero,abs_of_nonneg (sub_nonneg.mpr (hpcl hz))] at hdep
    have H1 : dist (vertical z.re y) z = y-z.im := by
      simp [Complex.dist_eq_re_im,vertical,Real.sqrt_sq_eq_abs,abs_of_pos (sub_pos.mpr hy.1)]
    have H2 := dist_triangle (vertical z.re y) z c
    rw [H1] at H2
    have H3 : dist (vertical z.re y) c ≤ η*gap := by
      nlinarith [hdist hz, mul_le_mul_of_nonneg_left (hdist hz) hK.le,
        mul_le_mul_of_nonneg_right hbr hgap'.le, hy.2]
    have hh := hw S hL ht hgap (vertical z.re y) hy.2 H3
    exact ⟨freeHodograph_analytic S ht _ hh.1, hh.2⟩
  have control (z : ℂ) (hz : z ∈ P) : dist z c ≤ A * dist (H z) (x : ℂ) := by
    obtain ⟨hi,hr⟩ := bd hz
    have h1 := (H z - (x : ℂ)).abs_im_le_norm
    have h2 := (H z - (x : ℂ)).abs_re_le_norm
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero,← dist_eq_norm] at h1
    rw [Complex.sub_re,Complex.ofReal_re,← dist_eq_norm] at h2
    have hd' : g z.re-z.im ≤ dist (H z) (x : ℂ)/m := (le_div_iff₀ hm).mpr
      (by linarith [neg_abs_le (H z).im])
    have hor' := abs_sub_le z.re (H z).re x
    rw [abs_sub_comm z.re (H z).re] at hor'
    have ht' := dist_triangle z (apex g z.re) c
    have hdist' : dist z (apex g z.re) = g z.re-z.im := by
      simp [Complex.dist_eq_re_im,apex,Real.sqrt_sq_eq_abs,abs_of_nonpos (sub_nonpos.mpr (hpcl hz))]
    rw [hdist'] at ht'
    have H3 := dist_apex_le hg z.re x
    change dist (apex g z.re) c ≤ K * |z.re-x| at H3
    have H4 : |z.re-x| ≤ (M/m+1)*dist (H z) (x : ℂ) := by
      have HH := mul_le_mul_of_nonneg_left hd' hM.le
      simp only [div_eq_mul_inv] at HH ⊢
      linarith only [HH,hor',hr,h2]
    dsimp [A]
    have hmul := mul_le_mul_of_nonneg_left H4 hK.le
    simp only [div_eq_mul_inv] at hd' hmul ⊢
    linarith only [hd',hmul,ht',H3]
  have hpK : IsCompact P := (isCompact_closedBall _ _).inter_left isClosed_closure
  have hV : IsOpen V := isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hconv : Convex ℝ V := (convex_ball _ _).inter ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm)
  have reg (z : ℂ) (hz : z ∈ P) (hy : H z ∈ V) : z ∈ interior P ∧ AnalyticAt ℂ H z ∧ deriv H z ≠ 0 := by
    have hh : dist z c < b*gap := by
      have he := mul_lt_mul_of_pos_left (mem_ball.mp hy.1) hA
      nlinarith [control z hz, mul_pos hgap' (mul_pos hd hA), congrArg (· * gap) dId]
    have hf : z ∈ D := (hpcl hz).lt_of_ne (by
      intro he
      have heq : z = apex g z.re := Complex.ext rfl he
      have hh := (congrArg H heq).trans (htrace _)
      exact (show (H z).im < 0 from hy.2).ne (by simp [hh]))
    have hz' := hw S hL ht hgap z hf (hh.le.trans (mul_le_mul_of_nonneg_right rsmall hgap'.le))
    have hin : z ∈ interior P := mem_interior_iff_mem_nhds.mpr <|
      inter_mem (mem_of_superset ((isOpen_below hg.continuous).mem_nhds hf) subset_closure)
        (closedBall_mem_nhds_of_mem (mem_ball.mpr hh))
    exact ⟨hin,freeHodograph_analytic S ht _ hz'.1, fun hzero => by
      change deriv (freeHodograph S t) z = 0 at hzero
      have h := hz'.2.1
      rw [hzero] at h
      exact hm.not_ge h⟩
  have apin (y : ℝ) (hy : (y : ℂ) ∈ B) : apex g y ∈ P := by
    constructor
    · rw [closure_below hg.continuous]; exact (le_refl (g y))
    · apply (dist_apex_le hg y x).trans
      have hxy : |y-x| ≤ d*gap := by simpa [mem_ball,Complex.dist_eq_re_im,Real.sqrt_sq_eq_abs] using (mem_ball.mp hy).le
      nlinarith [mul_le_mul_of_nonneg_left hxy hK.le,mul_le_mul_of_nonneg_right dsmall hgap'.le]
  have real_unique (y : ℝ) (hy : (y : ℂ) ∈ B) : ∃! z, z ∈ P ∧ H z = (y : ℂ) := by
    refine ⟨apex g y,⟨apin y hy,htrace y⟩,fun z hz => ?_⟩
    obtain ⟨hi,hr⟩ := bd hz.1
    rw [hz.2,Complex.ofReal_im,neg_zero] at hi
    have he : z.im = g z.re := le_antisymm (hpcl hz.1) (le_of_not_gt (fun h => (mul_pos hm (sub_pos.mpr h)).not_ge hi))
    have ze : z = apex g z.re := Complex.ext rfl he
    have hx := (congrArg H ze).trans (htrace _)
    have hre : z.re = y := Complex.ofReal_injective (hx.symm.trans hz.2)
    exact ze.trans (congrArg _ hre)
  have bdry (w : ℂ) (hw' : w ∈ W \ V) : ∃! z, z ∈ P ∧ H z = w := by
    have hi : w.im = 0 := le_antisymm hw'.1.2 (le_of_not_gt fun h => hw'.2 ⟨hw'.1.1,h⟩)
    have hre : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hi]
    have hy : (w.re : ℂ) ∈ B := hre ▸ hw'.1.1
    simpa [hre] using real_unique w.re hy
  have hseed : ∃ w ∈ V, ∃! z, z ∈ P ∧ H z = w := by
    obtain ⟨J,hJ,hE,hdJ⟩ := freeHodograph_extension S ht hgap
    have hJn : deriv J c ≠ 0 := by
      rw [hdJ]
      apply inv_ne_zero
      intro hzero
      have h := congrArg Complex.re hzero
      norm_num [Complex.mul_re] at h
    obtain ⟨N,hN,hI⟩ := analytic_injOn_nhds hJ hJn
    obtain ⟨a,ha,haN⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (inter_mem hN hE)
    have haA : 0 < a/A := div_pos ha hA
    let f (s : ℝ) := vertical x (g x-s)
    have hft : Tendsto f (𝓝[>] 0) (𝓝 c) := by
      have hf : Continuous f := Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))
      simpa [f,c,apex,vertical] using (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    have hHt : Tendsto (H ∘ f) (𝓝[>] 0) (𝓝 (x : ℂ)) := (htrace x) ▸ cH.continuousAt.tendsto.comp hft
    have H1 := hft (ball_mem_nhds c (mul_pos hb hgap'))
    have H2 := hHt (ball_mem_nhds (x : ℂ) (mul_pos hd hgap'))
    have H3 := hHt (ball_mem_nhds (x : ℂ) haA)
    have ypos : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y := self_mem_nhdsWithin
    have hfound : ∀ᶠ y : ℝ in 𝓝[>] 0, 0 < y ∧ f y ∈ ball c (b*gap) ∧ (H ∘ f) y ∈ B ∧
        (H ∘ f) y ∈ ball (x : ℂ) (a/A) := by
      filter_upwards [ypos,H1,H2,H3] with y yy y1 y2 y3 using ⟨yy,y1,y2,y3⟩
    obtain ⟨y,hy,h₁,h₂,h₃⟩ := hfound.exists
    have hfi : f y ∈ D := by change g x-y < g x; linarith
    have hfy : f y ∈ P := ⟨subset_closure hfi,ball_subset_closedBall h₁⟩
    have hil := (bd hfy).1
    change m*(g x-(g x-y)) ≤ -(H (f y)).im at hil
    refine ⟨H (f y),⟨h₂,by change (H (f y)).im < 0; nlinarith [mul_pos hm hy]⟩,f y,⟨hfy,rfl⟩,?_⟩
    have hnear (z : ℂ) (hz : z ∈ P) (he : H z = H (f y)) : z ∈ closedBall c a := by
      have hbnd := control z hz
      rw [he] at hbnd
      have hh := (lt_div_iff₀ hA).mp (mem_ball.mp h₃)
      change dist (H (f y)) (x : ℂ) * A < a at hh
      exact mem_closedBall.mpr (by linarith)
    rintro z ⟨hz,he⟩
    have hyN := haN (hnear _ hfy rfl)
    have hzN := haN (hnear z hz he)
    exact hI hzN.1 hyN.1 ((hzN.2 (hpcl hz)).trans (he.trans (hyN.2 (hpcl hfy)).symm))
  obtain ⟨F,hF,hA',spec⟩ := analytic_compact_inverse hpK cH.continuousOn hV hconv.isPreconnected
    (fun z hw => ⟨hw.1,(show z.im < 0 from hw.2).le⟩ : V ⊆ W) reg hseed bdry
  refine ⟨F,hA',hF,fun y hy => ?_,fun v hv => hdist (spec v hv).1⟩
  exact (real_unique y hy).unique (spec _ ⟨hy,by simp⟩) ⟨apin y hy,htrace y⟩

end Muskat.Proof
