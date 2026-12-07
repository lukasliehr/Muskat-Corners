module

public import Muskat.Analysis.ConformalDomains
public import Muskat.One.Flow

@[expose] public section

/-! Harmonic conjugates and the conformal coordinate associated to a normalized pressure. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Function
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem harmonicAt_comp_analytic {p : ℂ → ℝ} {f : ℂ → ℂ} {z : ℂ}
    (hp : HarmonicAt p (f z)) (hf : AnalyticAt ℂ f z) : HarmonicAt (p ∘ f) z := by
  obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp (isOpen_setOf_harmonicAt p) (f z) hp
  obtain ⟨H, hH, he⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq
    (show HarmonicOnNhd p (ball (f z) r) from hB)
  apply (harmonicAt_congr_nhds (f₂ := fun w => (H (f w)).re) ?_).mpr
    ((hH _ (mem_ball_self hr)).comp hf).harmonicAt_re
  filter_upwards [hf.continuousAt (ball_mem_nhds (f z) hr)] with w hw using (he hw).symm

/-- On any proper simply connected open set a real harmonic function has a
single-valued harmonic conjugate, obtained by transporting the disk primitive. -/
theorem exists_holomorphic_re_eq {U : Set ℂ} {p : ℂ → ℝ} (hU : IsOpen U)
    (hconn : IsSimplyConnected U) (hne : U ≠ univ) (hp : HarmonicOnNhd p U) :
    ∃ H : ℂ → ℂ, AnalyticOnNhd ℂ H U ∧ EqOn (fun z => (H z).re) p U := by
  obtain ⟨z, hz⟩ := hconn.nonempty
  obtain ⟨F, hF, hb, _, hdn⟩ := Complex.exists_bijOn_unitBall_deriv_ne_zero hU hconn hne hz
  let e := hb.toPartialEquiv F U (ball 0 1)
  let G : ℂ → ℂ := e.symm
  have hl (x : ℂ) (hx : x ∈ U) : G (F x) = x := e.left_inv hx
  have hg (x : ℂ) (hx : x ∈ ball 0 1) : G x ∈ U := e.map_target hx
  have hi (x : ℂ) (hx : x ∈ ball 0 1) : F (G x) = x := e.right_inv hx
  have hGd : DifferentiableOn ℂ G (ball 0 1) := by
    intro w hw
    have hz' := hg w hw
    have H := ((hF.analyticOnNhd hU _ hz').hasStrictDerivAt.to_local_left_inverse (hdn _ hz')
      (show ∀ᶠ v in 𝓝 (G w), G (F v) = v from
        eventually_of_mem (hU.mem_nhds hz') (fun v hv => hl v hv)))
    rw [hi w hw] at H
    exact H.hasDerivAt.differentiableAt.differentiableWithinAt
  have hP : HarmonicOnNhd (p ∘ G) (ball 0 1) := fun w hw =>
    harmonicAt_comp_analytic (hp _ (hg _ hw)) (hGd.analyticOnNhd isOpen_ball _ hw)
  obtain ⟨H, hH, he⟩ := hP.exists_analyticOnNhd_ball_re_eq
  exact ⟨H ∘ F, fun w hw => (hH _ (hb.mapsTo hw)).comp (hF.analyticOnNhd hU _ hw),
    fun w hw => (he (hb.mapsTo hw)).trans (congrArg p (hl w hw))⟩

theorem exists_pressure_conjugate {g : ℝ → ℝ} (hg : Continuous g) {p : ℂ → ℝ}
    (hp : IsPressure p (below g)) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (below g) ∧ ∀ z ∈ below g, (G z).im = -p z := by
  have hne : below g ≠ univ := by
    intro he
    exact (lt_irrefl (g 0)) (show apex g 0 ∈ below g from he ▸ mem_univ _)
  obtain ⟨H, hH, he⟩ := exists_holomorphic_re_eq (isOpen_below hg) (isSimplyConnected_below hg)
    hne hp.2.1
  refine ⟨fun z => -Complex.I * H z, fun z hz => analyticAt_const.mul (hH z hz), fun z hz => ?_⟩
  simp [Complex.mul_im, he hz]

theorem pressure_translate {D : Set ℂ} {p : ℂ → ℝ} (hp : IsPressure p D) (e : ℂ) :
    IsPressure (fun z => p (z+e)) ((fun z : ℂ => z+e) ⁻¹' D) := by
  obtain ⟨M, hM⟩ := hp.2.2.2.2
  refine ⟨hp.1.comp (continuous_id.add continuous_const), fun z hz =>
    harmonicAt_comp_analytic (hp.2.1 _ hz) (analyticAt_id.add analyticAt_const),
    fun z hz => hp.2.2.1 _ hz, fun z hz => hp.2.2.2.1 _ hz, M + |e.im|, ?_⟩
  intro z hz
  have h := hM (z+e) hz
  rw [Complex.add_im] at h
  calc
    _ = |(p (z+e) + (z.im + e.im)) + (-e.im)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by simpa using add_le_add_left h |e.im|)

/-- Upward displacements within the Lipschitz cone decrease the zero-extended pressure. -/
theorem pressure_cone_antitone {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hb : ∀ x, g x ≤ H) {p : ℂ → ℝ} (hp : IsPressure p (below g)) (e : ℂ)
    (he : L * |e.re| ≤ e.im) : ∀ z, p (z+e) ≤ p z := by
  apply pressure_order (pressure_translate hp e) hp (Y := H-e.im)
  · intro z hz
    have h := hg.dist_le_mul (z.re+e.re) z.re
    simp only [Real.dist_eq, add_sub_cancel_left] at h
    change z.im + e.im < g (z.re+e.re) at hz
    change z.im < g z.re
    linarith [le_abs_self (g (z.re+e.re)-g z.re)]
  · intro z hz
    change z.im + e.im < g (z.re+e.re) at hz
    linarith [hb (z.re+e.re)]

/-- The derivative of the pressure conjugate on a real affine line. -/
theorem hasDerivAt_on_complex_line {G : ℂ → ℂ} {a v : ℂ} {t : ℝ} {D : ℂ}
    (hG : HasDerivAt G D (a + t • v)) :
    HasDerivAt (fun s : ℝ => G (a+s • v)) (v*D) t := by
  have dl : HasDerivAt (fun s : ℝ => a+s • v) v t := by
    simpa using ((hasDerivAt_id t).smul_const v).const_add a
  exact (hG.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t dl

theorem conjugate_line_pressure {g : ℝ → ℝ} (hg : Continuous g) {p : ℂ → ℝ} {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (below g)) (hIm : ∀ z ∈ below g, (G z).im = -p z)
    (a v : ℂ) (t : ℝ) (hz : a+t • v ∈ below g) :
    HasDerivAt (fun s : ℝ => p (a+s • v)) (-(v*deriv G (a+t • v)).im) t := by
  have H := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t
    (hasDerivAt_on_complex_line (hG _ hz).differentiableAt.hasDerivAt)).neg
  apply H.congr_of_eventuallyEq
  have hl : Continuous (fun s : ℝ => a+s • v) := by fun_prop
  filter_upwards [hl.continuousAt ((isOpen_below hg).mem_nhds hz)] with s hs
  change p (a+s • v) = -(G (a+s • v)).im
  rw [hIm _ hs, neg_neg]

theorem pressure_line_antitone {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hb : ∀ x, g x ≤ H) {p : ℂ → ℝ} (hp : IsPressure p (below g))
    (a v : ℂ) (hv : L * |v.re| ≤ v.im) :
    Antitone (fun s : ℝ => p (a+s • v)) := by
  intro s t hst
  have hh : L * |((t-s) • v).re| ≤ ((t-s) • v).im := by
    simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.mul_im, add_zero, abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]
    simpa [mul_left_comm] using mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hst)
  have he := pressure_cone_antitone hg hb hp ((t-s) • v) hh (a+s • v)
  rw [add_assoc, ← add_smul, add_sub_cancel] at he
  exact he

theorem pressure_conjugate_deriv_cone {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hb : ∀ x, g x ≤ H) {p : ℂ → ℝ} (hp : IsPressure p (below g)) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (below g)) (hIm : ∀ z ∈ below g, (G z).im = -p z)
    {z : ℂ} (hz : z ∈ below g) :
    0 ≤ (deriv G z).re ∧ |(deriv G z).im| ≤ L * (deriv G z).re := by
  have hdir (v : ℂ) (hv : L * |v.re| ≤ v.im) : 0 ≤ (v * deriv G z).im := by
    have H := (pressure_line_antitone hg hb hp z v hv).deriv_nonpos (x := 0)
    rw [(conjugate_line_pressure hg.continuous hG hIm z v 0 (by simpa)).deriv] at H
    simp only [zero_smul, add_zero, neg_nonpos] at H
    exact H
  refine ⟨by simpa using hdir Complex.I (by simp), abs_le.mpr ⟨?_, ?_⟩⟩
  · have := hdir ⟨1,L⟩ (by simp)
    simp [Complex.mul_im] at this
    linarith
  · have := hdir ⟨-1,L⟩ (by simp)
    simp [Complex.mul_im] at this
    linarith

/-- The normalized holomorphic coordinate approaches unit derivative deep below the graph. -/
theorem pressure_deep_derivative {g : ℝ → ℝ} (hg : Continuous g) {H : ℝ} (hb : ∀ x, -H ≤ g x)
    {p : ℂ → ℝ} (hp : IsPressure p (below g)) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (below g)) (hIm : ∀ z ∈ below g, (G z).im = -p z) :
    ∃ d : ℝ, (∀ x, d < g x) ∧ ∀ x : ℝ, ‖deriv G ⟨x,d⟩ - 1‖ ≤ 1 / 2 := by
  obtain ⟨M, hM⟩ := hp.2.2.2.2
  let R := 2 * Real.exp M / Real.exp (-M)
  have hR : 0 < R := by dsimp [R]; positivity
  let d := -H - R - 1
  have hd : ∀ x, d < g x := fun x => by dsimp [d]; linarith [hb x]
  refine ⟨d, hd, ?_⟩
  intro x
  let z : ℂ := ⟨x,d⟩
  let f (w : ℂ) := Complex.exp (Complex.I * (G w - w))
  have hz : z ∈ below g := hd x
  have hB : closedBall z R ⊆ below g := by
    intro w hw
    have H₁ := (le_abs_self (w-z).im).trans (Complex.abs_im_le_norm (w-z))
    have H₂ := mem_closedBall.mp hw
    rw [dist_eq_norm] at H₂
    change w.im - d ≤ _ at H₁
    change w.im < g w.re
    dsimp [d] at H₁
    linarith [hb w.re]
  have hfa : AnalyticOnNhd ℂ f (below g) := fun w hw =>
    analyticAt_cexp.comp (analyticAt_const.mul ((hG w hw).sub analyticAt_id))
  have hfn (w : ℂ) (hw : w ∈ below g) : ‖f w‖ = Real.exp (p w + w.im) := by
    simp [f, Complex.norm_exp, hIm _ hw, add_comm]
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR
    (hfa.differentiableOn.diffContOnCl_ball hB)
    (fun w hw => (hfn w (hB (sphere_subset_closedBall hw))).le.trans
      (Real.exp_le_exp.mpr (abs_le.mp (hM w (hB (sphere_subset_closedBall hw)))).2))
  have hdf : HasDerivAt f (f z * (Complex.I * (deriv G z - 1))) z :=
    (((hG z hz).differentiableAt.hasDerivAt.sub (hasDerivAt_id z)).const_mul Complex.I).cexp
  rw [hdf.deriv, norm_mul, norm_mul, Complex.norm_I, one_mul] at hbound
  have hmin : Real.exp (-M) ≤ ‖f z‖ := (Real.exp_le_exp.mpr (abs_le.mp (hM z hz)).1).trans_eq
    (hfn z hz).symm
  have he : Real.exp M / R = Real.exp (-M) / 2 := by
    dsimp [R]; field_simp
  rw [he] at hbound
  have HH := (mul_le_mul_of_nonneg_right hmin (norm_nonneg (deriv G z-1))).trans hbound
  exact (le_of_mul_le_mul_left (show Real.exp (-M) * ‖deriv G z-1‖ ≤ Real.exp (-M) * (1/2) by
    linarith) (Real.exp_pos _))

/-- The pressure conjugate has everywhere positive real derivative. -/
theorem pressure_conjugate_deriv_re_pos {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) {p : ℂ → ℝ} (hp : IsPressure p (below g)) {G : ℂ → ℂ}
    (hG : AnalyticOnNhd ℂ G (below g)) (hIm : ∀ z ∈ below g, (G z).im = -p z) :
    ∀ z ∈ below g, 0 < (deriv G z).re := by
  obtain ⟨d, hd, hdG⟩ := pressure_deep_derivative hg.continuous (fun x => (abs_le.mp (hb x)).1)
    hp hG hIm
  have hpos : 0 < (deriv G ⟨0,d⟩).re := by
    have h := (neg_abs_le (deriv G ⟨0,d⟩ - 1).re)
    have h' := (Complex.abs_re_le_norm (deriv G ⟨0,d⟩ - 1)).trans (hdG 0)
    rw [Complex.sub_re, Complex.one_re] at h h'
    linarith
  rcases hG.deriv.is_constant_or_isOpen (isSimplyConnected_below hg.continuous).isPathConnected.isConnected.isPreconnected with h | h
  · obtain ⟨C,h⟩ := h
    intro z hz
    rw [h z hz, ← h ⟨0,d⟩ (hd 0)]
    exact hpos
  · intro z hz
    let V := Complex.re '' (deriv G '' below g)
    have hVo : IsOpen V := Complex.isOpenMap_re _ (h _ Subset.rfl (isOpen_below hg.continuous))
    have hzV : (deriv G z).re ∈ V := mem_image_of_mem _ (mem_image_of_mem _ hz)
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.mp hVo _ hzV
    have hv : (deriv G z).re - r/2 ∈ V := hB (by
      rw [mem_ball, Real.dist_eq]; simpa [abs_of_pos (half_pos hr)] using (half_lt_self hr))
    obtain ⟨_, ⟨w, hw, rfl⟩, he⟩ := hv
    have HH := (pressure_conjugate_deriv_cone hg (fun x => (abs_le.mp (hb x)).2) hp hG hIm hw).1
    change (deriv G w).re = _ at he
    linarith

/-- Interior data for the analytic pressure conjugate, with the normalization at depth. -/
structure PressureConjugate (g : ℝ → ℝ) (p : ℂ → ℝ) (L : ℝ≥0) where
  G : ℂ → ℂ
  analytic : AnalyticOnNhd ℂ G (below g)
  im_eq : ∀ z ∈ below g, (G z).im = -p z
  re_pos : ∀ z ∈ below g, 0 < (deriv G z).re
  slope : ∀ z ∈ below g, |(deriv G z).im| ≤ L * (deriv G z).re
  deep : ℝ
  deep_lt : ∀ x, deep < g x
  deep_deriv : ∀ x : ℝ, ‖deriv G ⟨x,deep⟩ - 1‖ ≤ 1 / 2

theorem exists_pressureConjugate {g : ℝ → ℝ} {p : ℂ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) (hp : IsPressure p (below g)) : Nonempty (PressureConjugate g p L) := by
  obtain ⟨G, hG, hi⟩ := exists_pressure_conjugate hg.continuous hp
  obtain ⟨d,hd,hd'⟩ := pressure_deep_derivative hg.continuous (fun x => (abs_le.mp (hb x)).1) hp hG hi
  exact ⟨⟨G,hG,hi,pressure_conjugate_deriv_re_pos hg hb hp hG hi,
    fun _ hz => (pressure_conjugate_deriv_cone hg (fun x => (abs_le.mp (hb x)).2) hp hG hi hz).2,
    d,hd,hd'⟩⟩

end Muskat.Proof
