module

public import Muskat.One.Chart

@[expose] public section

/-! Positive pressure levels and the bijective interior pressure chart. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Function
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.PressureConjugate

variable {g : ℝ → ℝ} {p : ℂ → ℝ} {L : ℝ≥0} (C : PressureConjugate g p L)

theorem vertical_affine (x y : ℝ) :
    (x : ℂ) + y • Complex.I = ⟨x,y⟩ := by
  apply Complex.ext <;> simp

theorem horizontal_affine (x d : ℝ) :
    (d : ℂ)*Complex.I + x • (1 : ℂ) = ⟨x,d⟩ := by
  apply Complex.ext <;> simp

theorem pressure_vertical_deriv (hg : Continuous g) {x y : ℝ} (hy : y < g x) :
    HasDerivAt (fun s : ℝ => p ⟨x,s⟩) (-(deriv C.G ⟨x,y⟩).re) y := by
  have H := conjugate_line_pressure hg C.analytic C.im_eq x Complex.I y
    (by rw [vertical_affine]; exact hy)
  simp only [vertical_affine] at H
  simpa using H

theorem real_vertical_deriv {x y : ℝ} (hy : y < g x) :
    HasDerivAt (fun s : ℝ => (C.G ⟨x,s⟩).re) (-(deriv C.G ⟨x,y⟩).im) y := by
  have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_on_complex_line
    (a := (x : ℂ)) (v := Complex.I) (t := y) (by
      rw [vertical_affine]; exact (C.analytic _ hy).differentiableAt.hasDerivAt))
  simp only [Function.comp_def, Complex.reCLM_apply, vertical_affine] at H
  simpa using H

include C in
theorem vertical_strictAnti (hg : Continuous g) (hp : IsPressure p (below g)) (x : ℝ) :
    StrictAntiOn (fun s : ℝ => p ⟨x,s⟩) (Iio (g x)) := by
  apply strictAntiOn_of_deriv_neg (convex_Iio _)
    ((hp.1.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id))).continuousOn)
  intro y hy
  have hy' : y < g x := by simpa using hy
  change deriv (fun s : ℝ => p ⟨x,s⟩) y < 0
  rw [(C.pressure_vertical_deriv hg hy').deriv]
  exact neg_lt_zero.mpr (C.re_pos _ hy')

include C in
/-- Every positive pressure level meets each vertical line exactly once. -/
theorem existsUnique_level (hg : Continuous g) (hp : IsPressure p (below g)) {H : ℝ}
    (hb : ∀ x, |g x| ≤ H) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    ∃! y : ℝ, y < g x ∧ p ⟨x,y⟩ = a := by
  let d := -H-a
  have hd : d < g x := by dsimp [d]; linarith [(abs_le.mp (hb x)).1]
  have hhi : p ⟨x,g x⟩ = 0 := hp.2.2.2.1 _ (show ¬ g x < g x from lt_irrefl _)
  have hlo : a ≤ p ⟨x,d⟩ := le_trans (by change a ≤ max 0 (-H-d); dsimp [d]; simp [ha.le])
    (pressure_flat_bounds hp hb ⟨x,d⟩).1
  have hcont : Continuous fun y : ℝ => p ⟨x,y⟩ :=
    hp.1.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id))
  obtain ⟨y,hy,hy'⟩ := intermediate_value_Icc' hd.le hcont.continuousOn
    (show a ∈ Icc (p ⟨x,g x⟩) (p ⟨x,d⟩) from ⟨hhi ▸ ha.le, hlo⟩)
  have hylt := lt_of_le_of_ne hy.2 (fun h => by subst y; linarith)
  refine ⟨y, ⟨hylt,hy'⟩, fun w hw => ?_⟩
  exact (C.vertical_strictAnti hg hp x).injOn hw.1 hylt (hw.2.trans hy'.symm)

theorem real_vertical_control (hg : Continuous g) {x y t : ℝ} (hy : y < g x) (ht : t < g x) :
    |(C.G ⟨x,t⟩).re - (C.G ⟨x,y⟩).re| ≤ L * |p ⟨x,t⟩ - p ⟨x,y⟩| := by
  wlog hyt : y ≤ t generalizing t y
  · rw [abs_sub_comm, abs_sub_comm (p _) (p _)]
    exact this ht hy (le_of_not_ge hyt)
  let A (s : ℝ) := (C.G ⟨x,s⟩).re - L * p ⟨x,s⟩
  let B (s : ℝ) := (C.G ⟨x,s⟩).re + L * p ⟨x,s⟩
  have dA (s : ℝ) (hs : s < g x) := (C.real_vertical_deriv hs).sub
    ((C.pressure_vertical_deriv hg hs).const_mul (L : ℝ))
  have dB (s : ℝ) (hs : s < g x) := (C.real_vertical_deriv hs).add
    ((C.pressure_vertical_deriv hg hs).const_mul (L : ℝ))
  have hA : MonotoneOn A (Iio (g x)) := monotoneOn_of_deriv_nonneg (convex_Iio _)
    (fun s hs => (dA s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dA s (by simpa using hs)).differentiableAt.differentiableWithinAt) (by
      intro s hs
      have HE : deriv A s = _ := (dA s (by simpa using hs)).deriv
      rw [HE]
      linarith [(abs_le.mp (C.slope ⟨x,s⟩ (show s < g x by simpa using hs))).2])
  have hB : AntitoneOn B (Iio (g x)) := antitoneOn_of_deriv_nonpos (convex_Iio _)
    (fun s hs => (dB s hs).continuousAt.continuousWithinAt)
    (fun s hs => (dB s (by simpa using hs)).differentiableAt.differentiableWithinAt) (by
      intro s hs
      have HE : deriv B s = _ := (dB s (by simpa using hs)).deriv
      rw [HE]
      linarith [(abs_le.mp (C.slope ⟨x,s⟩ (show s < g x by simpa using hs))).1])
  have H₁ := hA hy ht hyt
  have H₂ := hB hy ht hyt
  dsimp [A, B] at H₁ H₂
  apply (abs_le.mpr ⟨by linarith, by linarith⟩ : |(C.G ⟨x,t⟩).re - (C.G ⟨x,y⟩).re| ≤
    L * (p ⟨x,y⟩ - p ⟨x,t⟩)).trans
  exact mul_le_mul_of_nonneg_left (by rw [abs_sub_comm]; exact le_abs_self _) L.coe_nonneg

/-- Height at a prescribed pressure on the specified vertical line. -/
def levelHeight (g : ℝ → ℝ) (p : ℂ → ℝ) (x a : ℝ) : ℝ := by
  classical
  exact if h : ∃ y : ℝ, y < g x ∧ p ⟨x,y⟩ = a then h.choose else g x

/-- The real conjugate coordinate along one pressure level. -/
def levelCoordinate (a x : ℝ) := (C.G ⟨x,levelHeight g p x a⟩).re

include C in
theorem levelHeight_spec (hg : Continuous g) (hp : IsPressure p (below g)) {H : ℝ}
    (hb : ∀ x, |g x| ≤ H) (x : ℝ) {a : ℝ} (ha : 0 < a) :
    levelHeight g p x a < g x ∧ p ⟨x,levelHeight g p x a⟩ = a := by
  have E := (C.existsUnique_level hg hp hb x ha).exists
  simpa only [levelHeight, dif_pos E] using E.choose_spec

theorem levelCoordinate_deriv_pos (hg : Continuous g) (hp : IsPressure p (below g)) {H : ℝ}
    (hb : ∀ x, |g x| ≤ H) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ b > 0, HasDerivAt (C.levelCoordinate a) b x := by
  let z : ℂ := ⟨x,levelHeight g p x a⟩
  have hspec := C.levelHeight_spec hg hp hb x ha
  have hz : z ∈ below g := hspec.1
  let w := C.G z
  have hw : w.im = -a := (C.im_eq _ hz).trans (congrArg Neg.neg hspec.2)
  have hD := (C.analytic _ hz).hasStrictDerivAt
  have hdn : deriv C.G z ≠ 0 := by
    intro he
    have := C.re_pos z hz
    simp [he] at this
  let J := hD.localInverse C.G (deriv C.G z) z hdn
  have hJ : HasStrictDerivAt J (deriv C.G z)⁻¹ w := hD.to_localInverse hdn
  have hJw : J w = z := (hD.eventually_left_inverse hdn).self_of_nhds
  let j (t : ℝ) := w + (t : ℂ)
  have hj : HasStrictDerivAt j (1 : ℂ) 0 :=
    (Complex.ofRealCLM.hasStrictFDerivAt.hasStrictDerivAt.const_add w)
  have hj0 : j 0 = w := by simp [j]
  have hJj : HasStrictDerivAt J (deriv C.G z)⁻¹ (j 0) := hj0 ▸ hJ
  let k (t : ℝ) := (J (j t)).re
  have hk : HasStrictDerivAt k ((deriv C.G z)⁻¹).re 0 := by
    have H := Complex.reCLM.hasStrictFDerivAt.comp_hasStrictDerivAt 0
      ((hJj.hasStrictFDerivAt.restrictScalars ℝ).comp_hasStrictDerivAt 0 hj)
    simpa [k, Function.comp_def] using H
  have hk0 : k 0 = x := by simp [k, hj0, hJw, z]
  have hkpos : 0 < ((deriv C.G z)⁻¹).re := by
    rw [Complex.inv_re]; exact div_pos (C.re_pos _ hz) (Complex.normSq_pos.mpr hdn)
  let A (x' : ℝ) := C.levelCoordinate a x' - w.re
  have hjt : Tendsto j (𝓝 0) (𝓝 w) := hj0 ▸ hj.hasDerivAt.continuousAt.tendsto
  have hgerm : ∀ᶠ t : ℝ in 𝓝 0, A (k t) = t := by
    have hJt : Tendsto (J ∘ j) (𝓝 0) (𝓝 z) := hJw ▸ hJ.hasDerivAt.continuousAt.tendsto.comp hjt
    filter_upwards [hjt (hD.eventually_right_inverse hdn),
      hJt ((isOpen_below hg).mem_nhds hz)] with t h₁ h₂
    change C.G (J (j t)) = j t at h₁
    change J (j t) ∈ below g at h₂
    have hIm := C.im_eq _ h₂
    rw [h₁] at hIm
    have hyt : p (J (j t)) = a := by simpa [j, hw] using (congrArg Neg.neg hIm).symm
    have hE := C.levelHeight_spec hg hp hb (k t) ha
    have he : levelHeight g p (k t) a = (J (j t)).im :=
      (C.vertical_strictAnti hg hp _).injOn hE.1 h₂ (hE.2.trans hyt.symm)
    change (C.G ⟨k t,levelHeight g p (k t) a⟩).re - w.re = t
    rw [he]
    change (C.G (J (j t))).re - w.re = t
    rw [h₁]
    simp [j]
  have HA := hk.to_local_left_inverse hkpos.ne' hgerm
  rw [hk0] at HA
  refine ⟨_, inv_pos.mpr hkpos, ?_⟩
  simpa [A] using HA.hasDerivAt.add_const w.re

theorem levelCoordinate_strictMono (hg : Continuous g) (hp : IsPressure p (below g))
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) {a : ℝ} (ha : 0 < a) : StrictMono (C.levelCoordinate a) := by
  apply strictMono_of_deriv_pos
  intro x
  obtain ⟨b,hb',h⟩ := C.levelCoordinate_deriv_pos hg hp hb ha x
  rwa [h.deriv]

theorem levelCoordinate_continuous (hg : Continuous g) (hp : IsPressure p (below g))
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) {a : ℝ} (ha : 0 < a) : Continuous (C.levelCoordinate a) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  obtain ⟨_,_,h⟩ := C.levelCoordinate_deriv_pos hg hp hb ha x
  exact h.continuousAt

def deepCoordinate (x : ℝ) := (C.G ⟨x,C.deep⟩).re

theorem deepCoordinate_growth {x y : ℝ} (h : x ≤ y) :
    (1/2) * (y-x) ≤ C.deepCoordinate y - C.deepCoordinate x := by
  have H (s : ℝ) : HasDerivAt C.deepCoordinate (deriv C.G ⟨s,C.deep⟩).re s := by
    have H := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_on_complex_line
      (a := (C.deep : ℂ)*Complex.I) (v := 1) (t := s) (by
        rw [horizontal_affine]; exact (C.analytic _ (C.deep_lt s)).differentiableAt.hasDerivAt))
    simp only [Function.comp_def, Complex.reCLM_apply, horizontal_affine, one_mul] at H
    exact H
  apply mul_sub_le_image_sub_of_le_deriv (fun s => (H s).differentiableAt) _ h
  intro s
  rw [(H s).deriv]
  have h' := (Complex.abs_re_le_norm (deriv C.G ⟨s,C.deep⟩ - 1)).trans (C.deep_deriv s)
  rw [Complex.sub_re, Complex.one_re] at h'
  linarith [(abs_le.mp h').1]

theorem levelCoordinate_deep_bound (hg : Continuous g) (hp : IsPressure p (below g))
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    |C.levelCoordinate a x - C.deepCoordinate x| ≤ L * (a + max 0 (H-C.deep)) := by
  have S := C.levelHeight_spec hg hp hb x ha
  have P := (pressure_flat_bounds hp hb ⟨x,C.deep⟩).2
  have T := C.real_vertical_control hg (C.deep_lt x) S.1
  apply T.trans
  rw [S.2]
  apply mul_le_mul_of_nonneg_left _ L.coe_nonneg
  exact abs_le.mpr ⟨by linarith [le_max_left 0 (H-C.deep), pressure_nonneg hp ⟨x,C.deep⟩],
    by linarith [le_max_left 0 (H-C.deep), pressure_nonneg hp ⟨x,C.deep⟩]⟩

theorem deepCoordinate_ends : Tendsto C.deepCoordinate atTop atTop ∧
    Tendsto C.deepCoordinate atBot atBot := by
  constructor
  · apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (max 0 (2*(b-C.deepCoordinate 0)))] with x hx
    have h := C.deepCoordinate_growth (le_trans (le_max_left _ _) hx)
    linarith [le_trans (le_max_right _ _) hx]
  · apply Filter.tendsto_atBot.mpr
    intro b
    filter_upwards [eventually_le_atBot (min 0 (2*(b-C.deepCoordinate 0)))] with x hx
    have h := C.deepCoordinate_growth (le_trans hx (min_le_left _ _))
    linarith [le_trans hx (min_le_right _ _)]

theorem ends_of_deep_bound {u : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |u x - C.deepCoordinate x| ≤ M) :
    Tendsto u atTop atTop ∧ Tendsto u atBot atBot := by
  constructor
  · apply Filter.tendsto_atTop.mpr
    intro b
    filter_upwards [(Filter.tendsto_atTop.mp C.deepCoordinate_ends.1 (b+M))] with x hx
    linarith [(abs_le.mp (hM x)).1]
  · apply Filter.tendsto_atBot.mpr
    intro b
    filter_upwards [(Filter.tendsto_atBot.mp C.deepCoordinate_ends.2 (b-M))] with x hx
    linarith [(abs_le.mp (hM x)).2]

theorem bijOn_interior (hg : Continuous g) (hp : IsPressure p (below g))
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) : BijOn C.G (below g) {w | w.im < 0} := by
  refine ⟨fun z hz => show (C.G z).im < 0 by rw [C.im_eq z hz]; exact neg_lt_zero.mpr (hp.2.2.1 z hz), ?_, ?_⟩
  · intro z hz w hw h
    let a := p z
    have ha : 0 < a := hp.2.2.1 z hz
    have h₁ : p w = a := by
      have hh := congrArg Complex.im h
      rw [C.im_eq _ hz, C.im_eq _ hw, neg_inj] at hh
      exact hh.symm
    have hy (q : ℂ) (hq : q ∈ below g) (hq' : p q = a) : levelHeight g p q.re a = q.im := by
      have e := C.levelHeight_spec hg hp hb q.re ha
      exact (C.vertical_strictAnti hg hp _).injOn e.1 hq (e.2.trans hq'.symm)
    have hR : C.levelCoordinate a z.re = C.levelCoordinate a w.re := by
      simp only [levelCoordinate, hy z hz rfl, hy w hw h₁, Complex.eta, h]
    have hx := (C.levelCoordinate_strictMono hg hp hb ha).injective hR
    apply Complex.ext hx
    rw [← hy z hz rfl, ← hy w hw h₁, hx]
  · intro w hw
    let a := -w.im
    have ha : 0 < a := neg_pos.mpr hw
    have he := C.ends_of_deep_bound (C.levelCoordinate_deep_bound hg hp hb ha)
    obtain ⟨x,hx⟩ := (C.levelCoordinate_continuous hg hp hb ha).surjective he.1 he.2 w.re
    have S := C.levelHeight_spec hg hp hb x ha
    refine ⟨⟨x, levelHeight g p x a⟩, S.1, Complex.ext hx ?_⟩
    rw [C.im_eq _ S.1, S.2]
    exact neg_neg _

end Muskat.Proof.PressureConjugate
