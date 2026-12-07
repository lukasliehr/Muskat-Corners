module

public import Muskat.Analysis.HalfAnnulus

@[expose] public section

/-! Normal convergence to an actual tangential derivative of a holomorphic graph parametrization. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff ComplexConjugate

namespace Muskat.Proof

theorem halfDisk_norm_majorant {q : ℂ → ℂ} {r M e : ℝ} (hr : 0 < r)
    (hM : 0 ≤ M) (he : 0 ≤ e)
    (hc : ContinuousOn q {w | w.im ≤ 0 ∧ ‖w‖ ≤ r})
    (ha : AnalyticOnNhd ℂ q {w | w.im < 0 ∧ ‖w‖ < r})
    (hline : ∀ w : ℂ, w.im = 0 → ‖w‖ ≤ r → ‖q w‖ ≤ e)
    (harc : ∀ w : ℂ, w.im ≤ 0 → ‖w‖ = r → ‖q w‖ ≤ M)
    {z : ℂ} (hz : z.im < 0) (hnz : ‖z‖ < r) :
    ‖q z‖ ≤ e+M*halfDiskBarrier (z/(r : ℂ)) := by
  let V := {w : ℂ | w.im < 0 ∧ ‖w‖ < r}
  have ho : IsOpen V := (isOpen_lt Complex.continuous_im continuous_const).inter (isOpen_lt continuous_norm continuous_const)
  have hb : Bornology.IsBounded V := (isBounded_ball (x := (0 : ℂ)) (r := r)).subset (fun _ hw => mem_ball_zero_iff.mpr hw.2)
  have hcl : closure V ⊆ {w : ℂ | w.im ≤ 0 ∧ ‖w‖ ≤ r} :=
    closure_minimal (fun w (hw : w.im < 0 ∧ ‖w‖ < r) => (show w.im ≤ 0 ∧ ‖w‖ ≤ r from ⟨hw.1.le,hw.2.le⟩))
      ((isClosed_le Complex.continuous_im continuous_const).inter (isClosed_le continuous_norm continuous_const))
  by_cases hq : q z = 0
  · rw [hq,norm_zero]
    exact add_nonneg he (mul_nonneg hM (halfDiskBarrier_nonneg (by simp [Complex.div_ofReal_im,
      div_nonpos_of_nonpos_of_nonneg hz.le hr.le]) (by simp [abs_of_pos hr,(div_le_one hr).mpr hnz.le])))
  let a := conj (q z)/(‖q z‖ : ℂ)
  have ha1 : ‖a‖ = 1 := by simp [a,Complex.norm_conj,hq]
  have hae : (a*q z).re = ‖q z‖ := by
    change (conj (q z)/(‖q z‖ : ℂ)*q z).re = _
    rw [div_mul_eq_mul_div,←Complex.normSq_eq_conj_mul_self,←Complex.ofReal_div,Complex.ofReal_re,
      Complex.normSq_eq_norm_sq,sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hq)]
  have heq (w : ℂ) : (a*q w).re ≤ ‖q w‖ := by
    simpa [ha1] using (le_abs_self (a*q w).re).trans (Complex.abs_re_le_norm _)
  let u (w : ℂ) := (a*q w).re
  let p (w : ℂ) := e+M*halfDiskBarrier (w/(r : ℂ))
  have cu : ContinuousOn u (closure V) := Complex.continuous_re.comp_continuousOn
    (continuousOn_const.mul (hc.mono hcl))
  have hu : HarmonicOnNhd u V := fun w hw => (analyticAt_const.mul (ha w hw)).harmonicAt_re
  have cp : Continuous p := continuous_const.add (continuous_const.mul
    (halfDiskBarrier_continuous.comp (continuous_id.div_const _)))
  have hp : HarmonicOnNhd p V := fun w _ => (harmonicAt_const _).add
    ((show AnalyticAt ℂ (fun w : ℂ => (w/(r : ℂ))^2+2*Complex.I*(w/(r : ℂ))) w by fun_prop).harmonicAt_re.const_smul (c := M))
  rw [← hae]
  apply boundedHarmonicComparison_of_harmonic cu hu V ho hb Subset.rfl p cp.continuousOn hp _ z ⟨hz,hnz⟩
  intro w hw
  have ⟨hwi,hwr⟩ := hcl (frontier_subset_closure hw)
  have hn : ‖w/(r : ℂ)‖ = ‖w‖/r := by simp [abs_of_pos hr]
  have hi : (w/(r:ℂ)).im ≤ 0 := by simp [Complex.div_ofReal_im,div_nonpos_of_nonpos_of_nonneg hwi hr.le]
  rcases hwi.lt_or_eq with h | h
  · have H := hwr.eq_of_not_lt (fun h' => ((ho.frontier_eq ▸ hw : w ∈ closure V \ V).2 ⟨h,h'⟩))
    have HB := halfDiskBarrier_circle hi (by rw [hn,H,div_self hr.ne'])
    exact (heq w).trans <| (harc w hwi H).trans (by dsimp [p]; nlinarith [mul_le_mul_of_nonneg_left HB hM])
  · have HB := halfDiskBarrier_nonneg hi (by rwa [hn,div_le_one hr])
    exact (heq w).trans <| (hline w h hwr).trans (le_add_of_nonneg_right (mul_nonneg hM HB))

theorem norm_sub_upper_pole {w : ℂ} {v : ℝ} (hv : 0 < v) (hw : w.im ≤ 0) :
    ‖w‖ ≤ ‖w-(v : ℂ)*Complex.I‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.mul_I_im,
    Complex.ofReal_re,Complex.ofReal_im,neg_zero,sub_zero]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos hv.le hw,sq_nonneg v]

/-- At a zero boundary value, tangential derivative zero implies interior first-order
vanishing in the entire lower half-plane. -/
theorem analytic_boundary_littleO {f : ℂ → ℂ} (hc : Continuous f)
    (ha : AnalyticOnNhd ℂ f {w | w.im < 0}) (h0 : f 0 = 0)
    (hd : HasDerivAt (fun x : ℝ => f x) 0 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ z : ℂ, z.im < 0 → ‖z‖ < r → ‖f z‖ ≤ ε*‖z‖ := by
  let e := ε/4
  have he : 0 < e := by dsimp [e]; positivity
  have hsmall : ∀ᶠ (x : ℝ) in 𝓝 (0 : ℝ), ‖f (x : ℂ)‖ ≤ e*|x| := by
    simpa [h0,Real.norm_eq_abs] using hd.isLittleO.bound he
  obtain ⟨R,hR,hreal⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hsmall
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : ℂ) R).bddAbove_image hc.norm.continuousOn
  have hM' (w : ℂ) (hw : ‖w‖ ≤ R) : ‖f w‖ ≤ M := hM (mem_image_of_mem _ (mem_closedBall_zero_iff.mpr hw))
  have hMn : 0 ≤ M := (norm_nonneg (f 0)).trans (hM' 0 (by simpa using hR.le))
  have hh : Continuous (fun z : ℂ => (M/R)*halfDiskBarrier (z/(R : ℂ))) :=
    continuous_const.mul (halfDiskBarrier_continuous.comp (continuous_id.div_const _))
  have hE : (M/R)*halfDiskBarrier ((0 : ℂ)/(R:ℂ)) < e := by simp [halfDiskBarrier,he]
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hh.continuousAt (Iio_mem_nhds hE))
  refine ⟨min r R,lt_min hr hR,?_⟩
  intro z hz hzr
  let v := ‖z‖
  have hv : 0 < v := norm_pos_iff.mpr (fun h => by simp [h] at hz)
  let d (w : ℂ) := w-(v : ℂ)*Complex.I
  let q (w : ℂ) := f w/d w
  have hdne (w : ℂ) (hw : w.im ≤ 0) : d w ≠ 0 := by
    intro he
    have H := congrArg Complex.im he
    simp [d] at H
    linarith
  have hqc : ContinuousOn q {w : ℂ | w.im ≤ 0 ∧ ‖w‖ ≤ R} := hc.continuousOn.div
    (continuous_id.sub continuous_const).continuousOn (fun w hw => hdne w hw.1)
  have hqa : AnalyticOnNhd ℂ q {w : ℂ | w.im < 0 ∧ ‖w‖ < R} := fun w hw =>
    (ha w hw.1).div (analyticAt_id.sub analyticAt_const) (hdne w hw.1.le)
  have H := halfDisk_norm_majorant hR (div_nonneg hMn hR.le) he.le hqc hqa (fun w hwi hwr => ?_)
    (fun w hwi hwr => ?_) hz (hzr.trans_le (min_le_right _ _))
  · have H' : (M/R)*halfDiskBarrier (z/(R:ℂ)) < e := hball (mem_ball_zero_iff.mpr (hzr.trans_le (min_le_left _ _)))
    have hdz : ‖d z‖ ≤ 2*v := by
      have hh := norm_sub_le z ((v : ℂ)*Complex.I)
      simpa [d,abs_of_pos hv,two_mul,v] using hh
    change ‖f z/d z‖ ≤ _ at H
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hdne _ hz.le))] at H
    have H'' : e+M/R*halfDiskBarrier (z/(R:ℂ)) ≤ 2*e := by linarith
    have he' : 4*e = ε := by dsimp [e]; ring
    exact (H.trans (mul_le_mul_of_nonneg_right H'' (norm_nonneg _))).trans (by
      change 2*e*‖d z‖ ≤ ε*v
      nlinarith [mul_le_mul_of_nonneg_left hdz (show 0 ≤ 2*e by positivity),
        congrArg (fun x : ℝ => x*v) he'])
  · have hw : w = (w.re : ℂ) := Complex.ext rfl (by simpa using hwi)
    have H' := hreal (show w.re ∈ closedBall 0 R from mem_closedBall_zero_iff.mpr
      (by rw [Real.norm_eq_abs]; exact (Complex.abs_re_le_norm w).trans hwr))
    change ‖f w/d w‖ ≤ _
    rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (hdne _ hwi.le))]
    rw [← hw] at H'
    exact H'.trans (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm w).trans (norm_sub_upper_pole hv hwi.le)) he.le)
  · change ‖f w/d w‖ ≤ M/R
    rw [norm_div]
    exact div_le_div₀ hMn (hM' w hwr.le) hR (hwr ▸ norm_sub_upper_pole hv hwi)

/-- A nontangential kernel estimate identifies the complex derivative on normal
approach with the real tangential derivative at each differentiability point. -/
theorem normal_derivative_of_boundary_derivative {F : ℂ → ℂ} (hc : Continuous F)
    (ha : AnalyticOnNhd ℂ F {z | z.im < 0}) {x : ℝ} {d : ℂ}
    (hd : HasDerivAt (fun t : ℝ => F t) d x) :
    Tendsto (fun y : ℝ => deriv F ((x:ℂ)-(y:ℂ)*Complex.I)) (𝓝[>] 0) (𝓝 d) := by
  let f (z : ℂ) := F ((x:ℂ)+z) - F x - z*d
  have hfc : Continuous f := ((hc.comp (continuous_const.add continuous_id)).sub continuous_const).sub
    (continuous_id.mul continuous_const)
  have hfa : AnalyticOnNhd ℂ f {z | z.im < 0} := fun z hz =>
    (((ha ((x:ℂ)+z) (by simpa using hz)).comp (f := fun z : ℂ => (x:ℂ)+z)
      (analyticAt_const.add analyticAt_id)).sub analyticAt_const).sub (analyticAt_id.mul analyticAt_const)
  have hdt : HasDerivAt (fun t : ℝ => f t) 0 0 := by
    have H : HasDerivAt (fun t : ℝ => F (t : ℂ)) d (x+0) := by rwa [add_zero]
    simpa [f,Function.comp_def,Pi.sub_def,id_eq,← Complex.ofReal_add] using
      (((H.scomp 0 ((hasDerivAt_id 0).const_add x)).sub_const (F x)).sub
        ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := 0)).mul_const d))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r,hr,hB⟩ := analytic_boundary_littleO hfc hfa (by simp [f]) hdt (ε := ε/6) (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr))] with y hy hy'
  change 0 < y at hy
  change y < r/2 at hy'
  let c := -(y:ℂ)*Complex.I
  have hc' : ‖c‖ = y := by simp [c,abs_of_pos hy]
  have hci : c.im = -y := by simp [c]
  have hBall (w : ℂ) (hw : w ∈ closedBall c (y/2)) : w.im < 0 ∧ ‖w‖ ≤ 3*y/2 := by
    have hdist := mem_closedBall_iff_norm.mp hw
    have H := (le_abs_self (w-c).im).trans (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,hci] at H
    have T := norm_sub_norm_le w c
    rw [hc'] at T
    exact ⟨by linarith, by linarith⟩
  have hbound := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hy)
    (hfa.differentiableOn.diffContOnCl_ball (fun w hw => (hBall w hw).1))
    (fun w hw => (hB w (hBall w (sphere_subset_closedBall hw)).1 (by linarith [(hBall w (sphere_subset_closedBall hw)).2])).trans
      (mul_le_mul_of_nonneg_left (hBall w (sphere_subset_closedBall hw)).2 (show 0 ≤ ε/6 by positivity)))
  have hf' : HasDerivAt f (deriv F ((x:ℂ)+c)-d) c := by
    have H := (ha ((x:ℂ)+c) (by simp [hci,hy])).differentiableAt.hasDerivAt
    simpa only [f, Function.comp_def,one_mul,mul_one,Pi.sub_def,id_eq] using
      (((H.comp c ((hasDerivAt_id c).const_add (x:ℂ))).sub_const (F x)).sub ((hasDerivAt_id c).mul_const d))
  rw [hf'.deriv] at hbound
  rw [dist_eq_norm]
  have he : (x:ℂ)-(y:ℂ)*Complex.I = x+c := by dsimp [c]; ring
  rw [he]
  apply hbound.trans_lt
  rw [div_lt_iff₀ (half_pos hy)]
  nlinarith [mul_pos hε hy]

end Muskat.Proof
