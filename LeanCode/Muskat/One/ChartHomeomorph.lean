module

public import Muskat.One.ChartBoundary

@[expose] public section

/-! A proper extension of the pressure chart and its boundary normalization. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Function
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.PressureConjugate

variable {g : ℝ → ℝ} {p : ℂ → ℝ} {L : ℝ≥0} (C : PressureConjugate g p L)

/-- Above the graph extend the proper interior coordinate by vertical lines. -/
def planeExtension (B : ℝ → ℝ) (z : ℂ) : ℂ :=
  C.traceExtension B z + (max 0 (z.im-g z.re) : ℝ) * Complex.I

theorem planeExtension_of_mem {B : ℝ → ℝ} {z : ℂ} (hz : z ∈ below g) :
    C.planeExtension B z = C.G z := by
  simp [planeExtension, C.traceExtension_of_mem hz, max_eq_left (sub_nonpos.mpr (le_of_lt hz : z.im ≤ g z.re))]

theorem planeExtension_of_notMem {B : ℝ → ℝ} {z : ℂ} (hz : z ∉ below g) :
    C.planeExtension B z = ⟨B z.re, z.im-g z.re⟩ := by
  have H := le_of_not_gt (show ¬ z.im < g z.re from hz)
  apply Complex.ext <;> simp [planeExtension, C.traceExtension_of_notMem hz, max_eq_right (sub_nonneg.mpr H)]

theorem exists_plane_homeomorph (hg : Continuous g) (hp : IsPressure p (below g))
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) :
    ∃ (E : ℂ ≃ₜ ℂ) (B : ℝ → ℝ), StrictMono B ∧ Surjective B ∧ EqOn E C.G (below g) ∧
      (∀ z ∉ below g, E z = ⟨B z.re, z.im-g z.re⟩) := by
  obtain ⟨B, hc, hm, hBsur, _, herr⟩ := C.exists_trace_coordinate hg hp hb
  have hB := C.strictMono_traceCoordinate hg hp hc hm herr
  let J := C.planeExtension B
  have hjc : Continuous J := (C.continuous_traceExtension hg hp hc herr).add
    ((Complex.continuous_ofReal.comp
      (continuous_const.max (Complex.continuous_im.sub (hg.comp Complex.continuous_re)))).mul continuous_const)
  have hj (z : ℂ) (hz : z ∈ below g) : J z = C.G z := C.planeExtension_of_mem hz
  have hj' (z : ℂ) (hz : z ∉ below g) : J z = ⟨B z.re,z.im-g z.re⟩ :=
    C.planeExtension_of_notMem hz
  have hsign (z : ℂ) : (J z).im < 0 ↔ z ∈ below g := by
    by_cases hz : z ∈ below g
    · simp [hj z hz, C.im_eq _ hz, hp.2.2.1 _ hz, hz]
    · simp [hj' z hz, hz, show ¬ z.im < g z.re from hz]
  have hbij := C.bijOn_interior hg hp hb
  have hinj : Injective J := by
    intro z w he
    by_cases hz : z ∈ below g
    · have hw := (hsign w).mp (he ▸ (hsign z).mpr hz)
      exact hbij.injOn hz hw (by simpa [hj _ hz,hj _ hw] using he)
    · have hw : w ∉ below g := fun hw => hz ((hsign z).mp (he ▸ (hsign w).mpr hw))
      rw [hj' z hz, hj' w hw] at he
      have hh := hB.injective (congrArg Complex.re he)
      apply Complex.ext hh
      have H' := congrArg Complex.im he
      change z.im-g z.re = w.im-g w.re at H'
      rwa [hh, sub_left_inj] at H'
  have hsur : Surjective J := by
    intro w
    by_cases hw : w.im < 0
    · obtain ⟨z,hz,he⟩ := hbij.surjOn hw
      exact ⟨z,(hj z hz).trans he⟩
    · obtain ⟨x,hx⟩ := hBsur w.re
      let z : ℂ := ⟨x,w.im+g x⟩
      have hz : z ∉ below g := (by change ¬ w.im+g x < g x; linarith)
      use z
      rw [hj' z hz]
      exact Complex.ext hx (by simp [z])
  have hproper : IsProperMap J := by
    apply isProperMap_iff_isCompact_preimage.mpr ⟨hjc,?_⟩
    intro K hK
    obtain ⟨M,hM⟩ := hK.isBounded.exists_norm_le
    obtain ⟨N,hN⟩ := hp.2.2.2.2
    obtain ⟨a,ha⟩ := hBsur (-(M+L*M))
    obtain ⟨b,hb'⟩ := hBsur (M+L*M)
    apply isCompact_iff_isClosed_bounded.mpr ⟨hK.isClosed.preimage hjc,?_⟩
    apply isBounded_iff_forall_norm_le.mpr
    use |a| + |b| + |N| + |H| + M
    intro z hz
    have hmz := hM (J z) hz
    have hr := (Complex.abs_re_le_norm (J z)).trans hmz
    have hi := (Complex.abs_im_le_norm (J z)).trans hmz
    have hzm : 0 ≤ M := (norm_nonneg _).trans hmz
    have hbx : |B z.re| ≤ M + L*M := by
      by_cases hd : z ∈ below g
      · rw [hj z hd, C.im_eq _ hd, abs_neg, abs_of_nonneg ((hp.2.2.1 z hd).le)] at hi
        rw [hj z hd] at hr
        have hdef := (herr z hd).trans (mul_le_mul_of_nonneg_left hi L.coe_nonneg)
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hr).1, (abs_le.mp hdef).2],
          by linarith [(abs_le.mp hr).2, (abs_le.mp hdef).1]⟩
      · rw [hj' z hd] at hr
        exact hr.trans (le_add_of_nonneg_right (mul_nonneg L.coe_nonneg hzm))
    have h₁ : a ≤ z.re := hB.le_iff_le.mp (ha ▸ (abs_le.mp hbx).1)
    have h₂ : z.re ≤ b := hB.le_iff_le.mp (hb' ▸ (abs_le.mp hbx).2)
    have hx : |z.re| ≤ |a|+|b| := abs_le.mpr
      ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩
    have hy : |z.im| ≤ |N| + |H| + M := by
      by_cases hd : z ∈ below g
      · rw [hj z hd, C.im_eq _ hd, abs_neg] at hi
        have hprec := hN z hd
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hprec).1, (abs_le.mp hi).2, le_abs_self N, abs_nonneg H],
          by linarith [(abs_le.mp hprec).2, hp.2.2.1 z hd, le_abs_self N, abs_nonneg H]⟩
      · rw [hj' z hd] at hi
        change |z.im-g z.re| ≤ M at hi
        exact abs_le.mpr ⟨by linarith [(abs_le.mp hi).1,(abs_le.mp (hb z.re)).1,le_abs_self H, abs_nonneg N],
          by linarith [(abs_le.mp hi).2,(abs_le.mp (hb z.re)).2,le_abs_self H, abs_nonneg N]⟩
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  exact ⟨(Equiv.ofBijective J ⟨hinj,hsur⟩).toHomeomorphOfContinuousClosed hjc hproper.isClosedMap,
    B,hB,hBsur,fun z hz => hj z hz,hj'⟩

end Muskat.Proof.PressureConjugate

namespace Muskat.Proof

/-- A boundary-normalized pressure chart for any bounded Lipschitz subgraph, extended
to a plane homeomorphism. Its analytic part maps the open lower half-plane to the fluid. -/
theorem exists_normalized_pressure_chart {g : ℝ → ℝ} {p : ℂ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {H : ℝ} (hb : ∀ x, |g x| ≤ H) (hp : IsPressure p (below g))
    (x₀ : ℝ) : ∃ F : ℂ ≃ₜ ℂ, F 0 = apex g x₀ ∧
      BijOn F {w | w.im < 0} (below g) ∧ AnalyticOnNhd ℂ F {w | w.im < 0} ∧
      AnalyticOnNhd ℂ F.symm (below g) ∧ (∀ w : ℂ, w.im < 0 → p (F w) = -w.im) ∧
      (∀ r : ℝ, (F r).im = g (F r).re) ∧
      (∀ w : ℂ, w.im < 0 → 0 < (deriv F w).re ∧ |(deriv F w).im| ≤ L*(deriv F w).re) := by
  obtain ⟨C⟩ := exists_pressureConjugate hg hb hp
  obtain ⟨E,B,_,_,hEG,hout⟩ := C.exists_plane_homeomorph hg.continuous hp hb
  let T := E.trans (Homeomorph.addRight (-(B x₀ : ℂ)))
  have ht (z : ℂ) : T z = E z + -(B x₀ : ℂ) := rfl
  have ha (z : ℂ) (hz : z ∈ below g) : (T : ℂ → ℂ) =ᶠ[𝓝 z] (fun w => C.G w + -(B x₀ : ℂ)) :=
    eventually_of_mem ((isOpen_below hg.continuous).mem_nhds hz) (fun w hw => by rw [ht, hEG hw])
  have hd (z : ℂ) (hz : z ∈ below g) : HasStrictDerivAt T (deriv C.G z) z :=
    ((C.analytic _ hz).hasStrictDerivAt.add_const _).congr_of_eventuallyEq (ha z hz).symm
  have hIm (z : ℂ) (hz : z ∈ below g) : (T z).im = -p z := by simp [ht, hEG hz, C.im_eq z hz]
  have hH (z : ℂ) : (T z).im < 0 ↔ z ∈ below g := by
    by_cases hz : z ∈ below g
    · simp [hIm z hz,hz,hp.2.2.1 z hz]
    · simp [ht, hout z hz, hz, show ¬ z.im < g z.re from hz]
  have hsym (w : ℂ) : T.symm w ∈ below g ↔ w.im < 0 := by
    rw [← hH, T.apply_symm_apply]
  have hD (w : ℂ) (hw : w.im < 0) : HasStrictDerivAt T.symm (deriv C.G (T.symm w))⁻¹ w := by
    have hz := (hsym w).mpr hw
    have hn : deriv C.G (T.symm w) ≠ 0 := fun h =>
      (C.re_pos _ hz).not_ge (by simp [h])
    simpa using (hd _ hz).to_local_left_inverse hn
      (Eventually.of_forall (fun z => T.symm_apply_apply z))
  refine ⟨T.symm, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply T.injective
    rw [T.apply_symm_apply, ht, hout _ (show ¬ g x₀ < g x₀ from lt_irrefl _)]
    apply Complex.ext <;> simp [apex]
  · exact ⟨fun w hw => (hsym w).mpr hw,T.symm.injective.injOn,fun z hz =>
      ⟨T z,(hH z).mpr hz,T.symm_apply_apply z⟩⟩
  · apply DifferentiableOn.analyticOnNhd _ (isOpen_lt Complex.continuous_im continuous_const)
    exact fun w hw => (hD w hw).hasDerivAt.differentiableAt.differentiableWithinAt
  · exact (fun z hz => ((C.analytic z hz).add analyticAt_const).congr (ha z hz).symm)
  · intro w hw
    have h := hIm _ ((hsym w).mpr hw)
    rw [T.apply_symm_apply] at h
    linarith
  · intro r
    have hz : T.symm (r : ℂ) ∉ below g := fun hz => (lt_irrefl (0 : ℝ)) ((hsym _).mp hz)
    have h := congrArg Complex.im (T.apply_symm_apply (r : ℂ))
    rw [ht, hout _ hz] at h
    simpa only [Complex.add_im, Complex.neg_im, Complex.ofReal_im, neg_zero, add_zero, sub_eq_zero] using h
  · intro w hw
    have hz := (hsym w).mpr hw
    rw [(hD w hw).hasDerivAt.deriv]
    let d := deriv C.G (T.symm w)
    have hpos : 0 < d.re := C.re_pos _ hz
    have hn : 0 < Complex.normSq d := Complex.normSq_pos.mpr (fun he => hpos.not_ge (by simp [he]))
    change 0 < d⁻¹.re ∧ |d⁻¹.im| ≤ L*d⁻¹.re
    rw [Complex.inv_re,Complex.inv_im]
    refine ⟨div_pos hpos hn,?_⟩
    rw [abs_div, abs_neg, abs_of_pos hn, mul_div_assoc']
    exact div_le_div_of_nonneg_right (C.slope _ hz) hn.le

theorem exists_pressureCoordinate (S : OneFluid) (x₀ : ℝ) : ∃ F, IsPressureCoordinate S x₀ F := by
  obtain ⟨L, hL⟩ := S.lipschitz
  obtain ⟨H, hH⟩ := S.bounded
  obtain ⟨F, h₀, hb, hd, _, hP, _, _⟩ := exists_normalized_pressure_chart hL hH (S.pressure 0 le_rfl) x₀
  exact ⟨F,hd.differentiableOn,hb,h₀,F.continuous.continuousWithinAt,fun z hz => hP z hz⟩

/-- Boundary normalization fixes the real-translation freedom on the open half-plane. -/
theorem pressureCoordinate_unique {S : OneFluid} {x₀ : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsPressureCoordinate S x₀ F₁) (h₂ : IsPressureCoordinate S x₀ F₂) :
    EqOn F₁ F₂ {w | w.im < 0} := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨A,hA,hAB,_,hAinv,hAP,_,_⟩ := exists_normalized_pressure_chart hL hH (S.pressure 0 le_rfl) x₀
  let U := {w : ℂ | w.im < 0}
  have hU : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
  have hconn : IsConnected U := ((convex_Iio (0 : ℝ)).linear_preimage Complex.imLm).isConnected
    ⟨-Complex.I, by simp⟩
  have hcl : (0 : ℂ) ∈ closure U := by
    change 0 ∈ closure (below (fun _ => 0))
    rw [closure_below continuous_const]
    exact (le_refl (0 : ℝ))
  haveI := mem_closure_iff_nhdsWithin_neBot.mp hcl
  have he {F : ℂ → ℂ} (hF : IsPressureCoordinate S x₀ F) : EqOn F A U := by
    obtain ⟨hd,hb,h₀,hc,hp⟩ := hF
    let d (w : ℂ) := A.symm (F w) - w
    have hda : AnalyticOnNhd ℂ d U := fun w hw =>
      ((hAinv _ (hb.mapsTo hw)).comp (hd.analyticOnNhd hU w hw)).sub analyticAt_id
    have hIm (w : ℂ) (hw : w ∈ U) : (d w).im = 0 := by
      obtain ⟨y,hy,hyw⟩ := hAB.surjOn (hb.mapsTo hw)
      have H₁ := hAP _ hy
      rw [hyw, hp _ hw, neg_inj] at H₁
      simp [d, ← hyw, H₁]
    obtain ⟨k,hk⟩ := hda.eq_const_of_im_eq_const hIm hU hconn
    have hc' : ContinuousWithinAt d U 0 :=
      (A.symm.continuous.continuousAt.comp_continuousWithinAt hc).sub continuousWithinAt_id
    have hlim : Tendsto d (𝓝[U] 0) (𝓝 k) :=
      tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw => (hk w hw).symm)
    have hzero : k = 0 := by simpa [d, h₀, ← hA] using tendsto_nhds_unique hlim hc'.tendsto
    intro w hw
    have h := hk w hw
    rw [hzero] at h
    exact A.symm.injective (by simpa only [A.symm_apply_apply] using (sub_eq_zero.mp h))
  exact (he h₁).trans (he h₂).symm

theorem loadFactor_chart_independent {S : OneFluid} {x₀ : ℝ} {F₁ F₂ : ℂ → ℂ}
    (h₁ : IsPressureCoordinate S x₀ F₁) (h₂ : IsPressureCoordinate S x₀ F₂) (t : ℝ) :
    loadFactor S F₁ t = loadFactor S F₂ t := by
  unfold loadFactor
  congr 1; funext y
  congr 1; funext hy
  rw [pressureRay, pressureRay, pressureCoordinate_unique h₁ h₂ (x := -(y : ℂ)*Complex.I)
    (by change (-(y : ℂ)*Complex.I).im < 0; simpa using hy)]

end Muskat.Proof
