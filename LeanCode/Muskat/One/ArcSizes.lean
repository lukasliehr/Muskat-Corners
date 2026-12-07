module

public import Muskat.One.BoundaryArcs

@[expose] public section

/-! Boundary arc size and horizontal distortion on a parameter half-disk. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem halfDisk_analytic_re {G : ℂ → ℂ} (ha : AnalyticOnNhd ℂ G {w | w.im < 0})
    (hn : ∀ w : ℂ, w.im < 0 → 0 ≤ (G w).re) {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    (∫ x in Icc (-(2*y)) (2*y), (G (⟨x,-t⟩ : ℂ)).re) ≤ 20*π*y*(G (⟨0,-(t+y)⟩ : ℂ)).re := by
  let T (w : ℂ) := w-(t : ℂ)*Complex.I
  have hm (w : ℂ) (hw : w.im ≤ 0) : (T w).im < 0 := by simp [T]; linarith
  have hc : ContinuousOn (fun w => (G (T w)).re) {w : ℂ | w.im ≤ 0} := fun w hw =>
    ((Complex.continuous_re.continuousAt.comp (ha _ (hm w hw)).continuousAt).comp
      (continuous_id.sub continuous_const).continuousAt).continuousWithinAt
  have hI := halfDisk_boundary_integral_le (u := fun w => (G (T w)).re) hy
    (fun w hw => ((ha _ (hm w hw.1.le)).comp (f := T) (by dsimp [T]; fun_prop)).harmonicAt_re)
    hc (fun w hw _ => hn _ (hm w hw))
  have hr (x : ℝ) : T x = ⟨x,-t⟩ := by apply Complex.ext <;> simp [T]
  have hi : T ⟨0,-y⟩ = ⟨0,-(t+y)⟩ := by apply Complex.ext <;> simp [T] <;> ring
  simpa only [hr,hi] using hI

/-- On every horizontal line the local displacement is controlled from above and
below by the derivative one box depth further down. -/
theorem horizontal_box_distortion {t y a b : ℝ} (ht : 0 < t) (hy : 0 < y) (hab : a ≤ b)
    (hJ : Icc a b ⊆ Icc (-(2*y)) (2*y)) :
    let z (x : ℝ) : ℂ := ⟨x,-t⟩
    let D := ‖deriv C.F (⟨0,-(t+y)⟩ : ℂ)‖
    let d := (C.F (z b)).re - (C.F (z a)).re
    let A := 1+(C.slopeBound : ℝ)
    ‖C.F (z b)-C.F (z a)‖ ≤ A*20*π*y*D ∧
      (b-a)^2 * D ≤ (80*π*A^2)*y*d := by
  intro z D d A
  let I := Icc (-(2*y)) (2*y)
  let J := Icc a b
  let f (x : ℝ) := deriv C.F (z x)
  let U (x : ℝ) := (f x).re
  let V (x : ℝ) := (f x)⁻¹.re
  have hA : 0 < A := by dsimp [A]; positivity
  have hz (x : ℝ) : (z x).im < 0 := neg_lt_zero.mpr ht
  have hpos (x : ℝ) : 0 < U x := C.deriv_re _ (hz x)
  have hne (x : ℝ) : f x ≠ 0 := fun h => (hpos x).ne' (congrArg Complex.re h)
  have hF (x : ℝ) : ‖f x‖ ≤ A*U x := by
    have H := Complex.norm_le_abs_re_add_abs_im (f x)
    rw [abs_of_pos (hpos x)] at H
    have h := C.deriv_slope _ (hz x)
    change |(f x).im| ≤ _ at h
    change ‖f x‖ ≤ (1+(C.slopeBound : ℝ))*(f x).re
    nlinarith
  have hV (x : ℝ) : (U x)⁻¹ ≤ A^2 * V x := by
    change _ ≤ A^2 * (f x)⁻¹.re
    rw [Complex.inv_re,Complex.normSq_eq_norm_sq,← mul_div_assoc, inv_eq_one_div,div_le_div_iff₀
      (hpos x) (sq_pos_of_pos (norm_pos_iff.mpr (hne x)))]
    have H := (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hA.le (hpos x).le)).mpr (hF x)
    dsimp [U] at H ⊢; nlinarith
  have hU (w : ℂ) (hw : w.im < 0) : 0 ≤ (deriv C.F w).re := (C.deriv_re w hw).le
  have hN (w : ℂ) (hw : w.im < 0) : deriv C.F w ≠ 0 := fun he => (C.deriv_re w hw).ne' (congrArg Complex.re he)
  have hV' (w : ℂ) (hw : w.im < 0) : 0 ≤ (deriv C.F w)⁻¹.re := by
    rw [Complex.inv_re]; exact div_nonneg (hU _ hw) (Complex.normSq_nonneg _)
  have huB := halfDisk_analytic_re C.analytic.deriv hU ht hy
  have hvB := halfDisk_analytic_re (G := fun w => (deriv C.F w)⁻¹)
    (fun w hw => (C.analytic.deriv _ hw).inv (hN w hw)) hV' ht hy
  have hzC : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have cf : Continuous f := continuous_iff_continuousAt.mpr (fun x =>
    (C.analytic.deriv _ (hz x)).continuousAt.comp (f := z) hzC.continuousAt)
  have cu : Continuous U := Complex.continuous_re.comp cf
  have cv : Continuous V := Complex.continuous_re.comp (cf.inv₀ hne)
  have huI : IntegrableOn U I := cu.continuousOn.integrableOn_compact isCompact_Icc
  have hvI : IntegrableOn V I := cv.continuousOn.integrableOn_compact isCompact_Icc
  let c : ℂ := ⟨0,-(t+y)⟩
  have hdpos : 0 < D := norm_pos_iff.mpr (hN c (neg_lt_zero.mpr (add_pos ht hy)))
  have hUI : (∫ x in J, U x) ≤ 20*π*y*D := by
    apply (setIntegral_mono_set huI (ae_of_all _ (fun x => (hpos x).le)) (ae_of_all _ (fun x hx => hJ hx))).trans
    apply huB.trans
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) (by positivity)
  have hVI : (∫ x in J, V x) ≤ 20*π*y*D⁻¹ := by
    apply (setIntegral_mono_set hvI (ae_of_all _ (fun x => hV' _ (hz x))) (ae_of_all _ (fun x hx => hJ hx))).trans
    apply hvB.trans
    have hh := (le_abs_self (deriv C.F c)⁻¹.re).trans (Complex.abs_re_le_norm _)
    rw [norm_inv] at hh
    exact mul_le_mul_of_nonneg_left hh (by positivity)
  have hd (x : ℝ) : HasDerivAt (fun x => C.F (z x)) (f x) x := by
    have he (v : ℝ) : z v = (v : ℂ)-(t : ℂ)*Complex.I := by apply Complex.ext <;> simp [z]
    have hdz : HasDerivAt z 1 x := by
      change HasDerivAt (fun v => z v) 1 x
      simp_rw [he]; exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt.sub_const _
    simpa [f,Function.comp_def] using ((C.analytic _ (hz x)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (f := z) x hdz
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b) (fun x _ => hd x)
    (cf.intervalIntegrable _ _)
  have hr := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a) (b := b)
    (fun x _ => Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hd x)) (cu.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at hi hr
  change (∫ x in J, U x) = d at hr
  constructor
  · rw [← hi]
    have H := norm_integral_le_integral_norm (μ := volume.restrict J) f
    have H' := setIntegral_mono_on (s := J) (μ := volume) (cf.norm.continuousOn.integrableOn_compact isCompact_Icc)
      ((cu.const_mul A).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc (fun x _ => hF x)
    rw [integral_const_mul] at H'
    exact (H.trans H').trans ((mul_le_mul_of_nonneg_left hUI hA.le).trans_eq (by ring))
  · let Q := A^2*(20*π*y/D)
    have hQ : 0 < Q := by dsimp [Q]; positivity
    let k := (b-a)/(2*Q)
    have hk : 0 ≤ k := div_nonneg (sub_nonneg.mpr hab) (by positivity)
    have HH (x : ℝ) : k ≤ U x+(k^2*A^2)*V x := by
      have hh : k ≤ U x + k^2*(U x)⁻¹ := by
        rw [← div_eq_mul_inv, ← sub_le_iff_le_add',le_div_iff₀ (hpos x)]
        nlinarith [sq_nonneg (U x-k),sq_nonneg (U x),sq_nonneg k]
      nlinarith [mul_le_mul_of_nonneg_left (hV x) (sq_nonneg k)]
    have hconst : IntegrableOn (fun _ : ℝ => k) J volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
    have hVJ : IntegrableOn (fun x => (k^2*A^2)*V x) J := (hvI.mono_set hJ).const_mul _
    have H := integral_mono hconst ((huI.mono_set hJ).add hVJ) HH
    change (∫ _ in Icc a b,k) ≤ (∫ x in J, U x+(k^2*A^2)*V x) at H
    rw [setIntegral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
      smul_eq_mul,integral_add (huI.mono_set hJ) hVJ,integral_const_mul,hr] at H
    have HH' : (b-a)*k ≤ d+k^2*Q := H.trans (by
      have hh := mul_le_mul_of_nonneg_left hVI (show 0 ≤ k^2*A^2 by positivity)
      dsimp [Q]; rw [div_eq_mul_inv]; linarith)
    have HE : k*(2*Q) = b-a := div_mul_cancel₀ _ (by positivity)
    have Hd : (b-a)^2 ≤ 4*Q*d := by
      rw [← HE] at HH' ⊢
      nlinarith only [mul_le_mul_of_nonneg_right HH' hQ.le]
    dsimp [Q] at Hd
    field_simp at Hd
    linarith

/-- Boundary version, valid for intervals containing the apex as well as flank arcs. -/
theorem boundary_box_distortion {y a b : ℝ} (hy : 0 < y) (hab : a ≤ b)
    (hJ : Icc a b ⊆ Icc (-(2*y)) (2*y)) :
    let D := ‖deriv C.F (-(y : ℂ)*Complex.I)‖
    let A := 1+(C.slopeBound : ℝ)
    ‖C.F (b : ℂ)-C.F (a : ℂ)‖ ≤ A*20*π*y*D ∧
      (b-a)^2 * D ≤ (80*π*A^2)*y*((C.F (b : ℂ)).re-(C.F (a : ℂ)).re) := by
  intro D A
  let z (x t : ℝ) : ℂ := ⟨x,-t⟩
  let T (t : ℝ) : ℂ := ⟨0,-(t+y)⟩
  have hc (x : ℝ) : Continuous (z x) := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk continuous_id.neg)
  have he (x : ℝ) : z x 0 = (x : ℂ) := by apply Complex.ext <;> simp [z]
  have hT : Continuous T := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_id.add continuous_const).neg)
  have ht0 : T 0 = -(y : ℂ)*Complex.I := by apply Complex.ext <;> simp [T]
  have hD : Tendsto (fun t => ‖deriv C.F (T t)‖) (𝓝[>] (0:ℝ)) (𝓝 D) := by
    have H := ((C.analytic.deriv _ (show (T 0).im < 0 by change -(0+y) < 0; linarith)).continuousAt.comp
      hT.continuousAt).norm.continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
    simpa [ht0, D, Function.comp_def] using H
  have hF (x : ℝ) : Tendsto (fun t => C.F (z x t)) (𝓝[>] (0:ℝ)) (𝓝 (C.F (x : ℂ))) := by
    simpa only [Function.comp_def,he] using ((C.F.continuous.comp (hc x)).continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
  have HH := eventually_of_mem (self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)) (fun t (ht : t ∈ Ioi (0 : ℝ)) =>
    C.horizontal_box_distortion ht hy hab hJ)
  constructor
  · exact le_of_tendsto_of_tendsto ((hF b).sub (hF a)).norm (hD.const_mul _) (HH.mono fun _ h => h.1)
  · exact le_of_tendsto_of_tendsto (hD.const_mul _) (((Complex.continuous_re.continuousAt.tendsto.comp
      (hF b)).sub (Complex.continuous_re.continuousAt.tendsto.comp (hF a))).const_mul _)
      (HH.mono fun _ h => h.2)

theorem boundary_radius_comparable {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ k > 0, ∃ K > 0, ∃ r > 0, ∀ u : ℝ, 0 < |u| → |u| ≤ r →
      k*C.rayRadius |u| ≤ ‖C.F (u : ℂ)-C.F 0‖ ∧ ‖C.F (u : ℂ)-C.F 0‖ ≤ K*C.rayRadius |u| := by
  obtain ⟨k,hk,K,hK,r,hr,H⟩ := C.rayRadius_comparable hg hs
  let A := 1+(C.slopeBound : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨1/(80*π*A^2*K),by positivity,A*20*π/k,by positivity,r,hr,?_⟩
  intro u hu hur
  let y := |u|
  let D := ‖deriv C.F (-(y : ℂ)*Complex.I)‖
  let N := ‖C.F (u : ℂ)-C.F 0‖
  have h₁ : N ≤ A*20*π*y*D ∧ y^2*D ≤ (80*π*A^2)*y*N := by
    rcases le_or_gt 0 u with h | h
    · have he : y = u := abs_of_nonneg h
      have hh := C.boundary_box_distortion hu h (fun x hx =>
        show -(2*y) ≤ x ∧ x ≤ 2*y from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      simp only [Complex.ofReal_zero,sub_zero] at hh
      refine ⟨hh.1,?_⟩
      have hr := (le_abs_self (C.F u - C.F 0).re).trans (Complex.abs_re_le_norm _)
      change (C.F u).re - (C.F 0).re ≤ N at hr
      have h' := hh.2.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ (80*π*A^2)*y by positivity))
      change u^2*D ≤ 80*π*A^2*y*N at h'
      exact (show y^2*D = u^2*D by rw [he]).trans_le h'
    · have he : y = -u := abs_of_neg h
      have hh := C.boundary_box_distortion hu h.le (fun x hx =>
        show -(2*y) ≤ x ∧ x ≤ 2*y from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
      simp only [Complex.ofReal_zero,zero_sub,norm_sub_rev (C.F 0)] at hh
      refine ⟨hh.1,?_⟩
      have hr := (le_abs_self (C.F 0 - C.F u).re).trans (Complex.abs_re_le_norm _)
      rw [norm_sub_rev] at hr
      change (C.F 0).re - (C.F u).re ≤ N at hr
      have h' := hh.2.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ (80*π*A^2)*y by positivity))
      change (-u)^2*D ≤ 80*π*A^2*y*N at h'
      exact (show y^2*D = (-u)^2*D by rw [he]).trans_le h'
  obtain ⟨hl,hh⟩ := H y hu hur
  change k*(y*D) ≤ C.rayRadius y at hl
  change C.rayRadius y ≤ K*(y*D) at hh
  have hy : y*D ≤ (80*π*A^2)*N := (le_of_mul_le_mul_left (a := y) (by nlinarith [h₁.2]) hu)
  change 1/(80*π*A^2*K)*C.rayRadius y ≤ N ∧ N ≤ A*20*π/k*C.rayRadius y
  constructor
  · rw [one_div_mul_eq_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hy hK.le]
  · rw [div_mul_eq_mul_div,le_div_iff₀ hk]
    nlinarith [mul_le_mul_of_nonneg_right h₁.1 hk.le,
      mul_le_mul_of_nonneg_left hl (show 0 ≤ A*20*π by positivity)]

end Muskat.Proof.CornerChart
