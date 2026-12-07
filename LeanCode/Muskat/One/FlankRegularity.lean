module

public import Muskat.One.FlankAngles
public import Muskat.Analysis.BoundaryGradient

@[expose] public section

/-! Compact upper and lower bounds for the derivative at smooth graph flanks. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem abs_halfDisk_comparison {f : ℂ → ℝ} {M e r : ℝ} (hM : 0 ≤ M) (he : 0 ≤ e)
    (hr : 0 < r) (ha : HarmonicOnNhd f {w | w.im < 0})
    (hc : ContinuousOn f {w | w.im ≤ 0}) (hb : ∀ w : ℂ, w.im ≤ 0 → |f w| ≤ M)
    (hedge : ∀ x : ℝ, |x| ≤ r → |f (x : ℂ)| ≤ e)
    {w : ℂ} (hw : w.im < 0) (hn : ‖w‖ < r) :
    |f w| ≤ e+3*M*‖w‖/r := by
  have hn' : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => by simp [h] at hw)
  have H (δ : ℝ) (hδ : 0 < δ) (hwδ : δ < ‖w‖) :
      |f w| ≤ e + M*(halfDiskBarrier (w/(r:ℂ))+halfDiskBarrier (-(δ : ℂ)/w)) := by
    refine abs_le.mpr ⟨neg_le.mp ?_,?_⟩
    · exact halfAnnulus_bound (u := -f) hM he hδ hr ha.neg (hc.neg.mono (fun _ hx => hx.1))
        (fun z hz _ => neg_le.mp (abs_le.mp (hb z hz)).1)
        (fun x _ hx => neg_le.mp (abs_le.mp (hedge x hx)).1) hw hwδ hn
    · exact halfAnnulus_bound hM he hδ hr ha (hc.mono (fun _ hx => hx.1)) (fun z hz _ => (abs_le.mp (hb z hz)).2)
        (fun x _ hx => (abs_le.mp (hedge x hx)).2) hw hwδ hn
  have hC : Continuous (fun t : ℝ => e+M*(halfDiskBarrier (w/(r:ℂ))+halfDiskBarrier (-(t:ℂ)/w))) :=
    continuous_const.add (continuous_const.mul (continuous_const.add
      (halfDiskBarrier_continuous.comp (Complex.continuous_ofReal.neg.div_const _))))
  have H₀ := ge_of_tendsto ((hC.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0 : ℝ)))
    (show ∀ᶠ (δ : ℝ) in 𝓝[>] (0:ℝ), |f w| ≤ e + M*(halfDiskBarrier (w/(r:ℂ))+halfDiskBarrier (-(δ:ℂ)/w)) from by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hn')] with t ht ht' using H t ht ht')
  have hz : halfDiskBarrier 0 = 0 := by simp [halfDiskBarrier]
  simp only [Complex.ofReal_zero,neg_zero,zero_div,hz,add_zero] at H₀
  let z := w/(r:ℂ)
  have hz' : ‖z‖ ≤ 1 := by simp [z,abs_of_pos hr,(div_le_one hr).mpr hn.le]
  have Hsq := Complex.sq_norm_sub_sq_re z
  have Hreal : halfDiskBarrier z ≤ 3*‖z‖ := by
    change (z^2+2*Complex.I*z).re ≤ _
    simp [pow_two,Complex.mul_re,Complex.mul_im]
    nlinarith [mul_nonneg (norm_nonneg z) (sub_nonneg.mpr hz'),sq_nonneg z.im,
      neg_abs_le z.im, Complex.abs_im_le_norm z]
  have Hn : ‖z‖=‖w‖/r := by simp [z,abs_of_pos hr]
  change |f w| ≤ e + M*halfDiskBarrier z at H₀
  rw [mul_div_assoc (3*M),← Hn]
  nlinarith [mul_le_mul_of_nonneg_left Hreal hM]

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem centered_chord_halfDisk {x θ e r : ℝ} (he : 0 ≤ e) (hr : 0 < r)
    (hθ : |θ| ≤ π) (H : ∀ h > 0, h ≤ r → ∀ u : ℝ, |u-x| ≤ r → |(C.chord h (u:ℂ)).arg-θ| ≤ e)
    {w : ℂ} (hw : w.im < 0) (hrw : ‖w-(x:ℂ)‖ < r) :
    |(deriv C.F w).arg-θ| ≤ e + 6*π*‖w-(x:ℂ)‖/r := by
  have HH := (Complex.continuousAt_arg (Or.inl (C.deriv_re w hw))).tendsto.comp (C.chord_tendsto hw)
  apply le_of_tendsto (HH.sub_const θ).abs
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds hr)] with h hh hhr
  let f (z : ℂ) := (C.chord h ((x : ℂ)+z)).arg-θ
  have hp (z : ℂ) (hz : z.im < 0) : HarmonicAt f z := by
    have H := harmonicAt_comp_analytic (C.chord_arg_harmonic hh ((x:ℂ)+z) (by simpa using hz))
      (show AnalyticAt ℂ (fun z : ℂ => (x:ℂ)+z) z by fun_prop)
    exact H.sub (harmonicAt_const θ)
  have hc : ContinuousOn f {w | w.im ≤ 0} := fun z hz =>
    (((C.chord_arg_continuous hh (z := (x : ℂ)+z) (by simpa using hz)).comp
      (continuous_const.add continuous_id).continuousAt).sub continuousAt_const).continuousWithinAt
  have Hb (z : ℂ) (_ : z.im ≤ 0) : |f z| ≤ 2*π := (abs_sub _ _).trans
    (by linarith [Complex.abs_arg_le_pi (C.chord h ((x:ℂ)+z))])
  have H' := abs_halfDisk_comparison (f := f) (by positivity : 0 ≤ 2*π) he hr hp hc Hb
    (fun u hu => by simpa [f,← Complex.ofReal_add] using H h hh (le_of_lt hhr) (x+u) (by simpa))
    (w := w-x) (by simpa) hrw
  change |(C.chord h w).arg-θ| ≤ _
  dsimp only [f] at H'
  rw [add_sub_cancel] at H'
  exact H'.trans_eq (by ring)

/-- On a compactly contained part of a smooth flank, the logarithmic derivative
has the integrable growth t^(-2/3) coming from the local half-Hölder trace angle. -/
theorem local_log_derivative_bound {a : ℝ} (hg : Continuous g)
    (hreg : ContDiffAt ℝ 2 g (C.boundaryAbscissa a))
    (hhold : ∃ d > 0, ∃ K > 0, ∀ x ∈ Icc (a-d) (a+d), ∀ z ∈ Icc (a-d) (a+d),
      |C.boundaryAbscissa x-C.boundaryAbscissa z| ≤ K*√|x-z|) :
    ∃ d > 0, ∃ T > 0, ∃ B > 0, ∀ {x t : ℝ}, |x-a| ≤ d → 0 < t → t ≤ T →
      ‖deriv (fun w : ℂ => Complex.log (deriv C.F w)) (⟨x,-t⟩ : ℂ)‖ ≤ B*t^(-2/3 : ℝ) := by
  obtain ⟨d,hd,K,hK,hθ⟩ := C.local_chord_angles hg hreg hhold
  let H (w : ℂ) := Complex.log (deriv C.F w)
  have hH (w : ℂ) (hw : w.im < 0) : AnalyticAt ℂ H w :=
    (analyticAt_clog (Or.inl (C.deriv_re w hw))).comp (C.analytic.deriv _ hw)
  have hc : Continuous (fun u : ℝ => u^(2/3:ℝ)) := Real.continuous_rpow_const (by norm_num)
  have hlim : Tendsto (fun u : ℝ => u^(2/3:ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (2/3:ℝ) ≠ 0)] using hc.continuousAt.tendsto (x := 0)
  have hlim' : Tendsto (fun u : ℝ => u^(1/3:ℝ)) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow (by norm_num : (1/3:ℝ) ≠ 0)] using
      (Real.continuous_rpow_const (q := (1/3:ℝ)) (by norm_num)).continuousAt.tendsto (x := 0)
  obtain ⟨T,hT,hT'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem (hlim (Iio_mem_nhds hd)) (hlim' (Iio_mem_nhds (by norm_num : (0:ℝ)<1/4))))
  let B := K+12*π
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨d,hd,T,hT,16*B,by positivity,?_⟩
  intro x t hx ht htT
  let z : ℂ := ⟨x,-t⟩
  let R := t^(2/3:ℝ)
  let v := t^(1/3:ℝ)
  have hR : 0 < R := Real.rpow_pos_of_pos ht _
  have hv : 0 < v := Real.rpow_pos_of_pos ht _
  have hev : R*v=t := by dsimp [R,v]; rw [← Real.rpow_add ht]; norm_num
  have hR' : R ≤ d := (hT' (mem_closedBall_zero_iff.mpr (by simpa [abs_of_pos ht] using htT))).1.le
  have hv' : v < 1/4 := (hT' (mem_closedBall_zero_iff.mpr (by simpa [abs_of_pos ht] using htT))).2
  have hrt : 2*t < R := by nlinarith [mul_lt_mul_of_pos_left hv' hR]
  have hroot : √R = v := by rw [Real.sqrt_eq_rpow,← Real.rpow_mul ht.le]; norm_num [v]
  have hnorm : ‖z-(x:ℂ)‖ = t := by
    have hh : z-(x:ℂ) = -(t:ℂ)*Complex.I := by apply Complex.ext <;> simp [z]
    simp [hh,abs_of_pos ht]
  have hdelta (w : ℂ) (hw : w ∈ ball z (t/2)) : w.im < 0 ∧ ‖w-(x:ℂ)‖ ≤ 2*t := by
    have h := mem_ball_iff_norm.mp hw
    have h' := (le_abs_self (w-z).im).trans (Complex.abs_im_le_norm (w-z))
    have hh := norm_sub_le_norm_sub_add_norm_sub w z (x : ℂ)
    rw [hnorm] at hh
    change w.im - (-t) ≤ _ at h'
    exact ⟨by linarith,by linarith⟩
  have H' := norm_deriv_le_of_im_near_const (half_pos ht) (mul_pos hB hv)
    (show DifferentiableOn ℂ H (ball z (t/2)) from fun w hw =>
      (hH w (hdelta w hw).1).differentiableAt.differentiableWithinAt) (b := C.boundaryAngle x) (by
      intro w hw
      have ⟨hi,hn⟩ := hdelta w hw
      have hangle : |C.boundaryAngle x| ≤ π := by
        dsimp [boundaryAngle]
        exact abs_le.mpr ⟨by linarith [Real.neg_pi_div_two_lt_arctan (deriv g (C.boundaryAbscissa x)), Real.pi_pos],
          by linarith [Real.arctan_lt_pi_div_two (deriv g (C.boundaryAbscissa x)), Real.pi_pos]⟩
      have h := C.centered_chord_halfDisk (show 0 ≤ K*√R by positivity) hR hangle
        (fun h hh hhr u hu => (hθ x hx).2 R hR hR' u hu h hh hhr) hi (hn.trans_lt hrt)
      change |(Complex.log (deriv C.F w)).im - _| ≤ _
      rw [Complex.log_im]
      rw [hroot] at h
      have hh : ‖w-(x:ℂ)‖/R ≤ 2*v := (div_le_iff₀ hR).mpr (by nlinarith only [hn,hev])
      dsimp only [B]
      nlinarith [mul_le_mul_of_nonneg_left hh (show 0 ≤ 6*π by positivity),
        show 6*π*‖w-(x:ℂ)‖/R = (6*π)*(‖w-(x:ℂ)‖/R) by ring])
  apply H'.trans
  apply le_of_eq
  have he : v/t = t^(-2/3:ℝ) := by dsimp [v]; rw [← Real.rpow_sub_one ht.ne']; norm_num
  rw [← he]; ring

/-- On a neighborhood of each smooth parameter point both the chart derivative
and its reciprocal are bounded, uniformly up to the boundary from the fluid. -/
theorem local_bounded_stretch {a : ℝ} (hg : Continuous g)
    (hreg : ContDiffAt ℝ 2 g (C.boundaryAbscissa a))
    (hhold : ∃ d > 0, ∃ K > 0, ∀ x ∈ Icc (a-d) (a+d), ∀ z ∈ Icc (a-d) (a+d),
      |C.boundaryAbscissa x-C.boundaryAbscissa z| ≤ K*√|x-z|) :
    ∃ d > 0, ∃ T > 0, ∃ M > 0, ∀ {x t : ℝ}, |x-a| ≤ d → 0 < t → t ≤ T →
      M⁻¹ ≤ ‖deriv C.F (⟨x,-t⟩ : ℂ)‖ ∧ ‖deriv C.F (⟨x,-t⟩ : ℂ)‖ ≤ M := by
  obtain ⟨d,hd,T,hT,B,hB,hgrad⟩ := C.local_log_derivative_bound hg hreg hhold
  let W (w : ℂ) := Complex.log (deriv C.F w)
  let z (x t : ℝ) : ℂ := ⟨x,-t⟩
  have ha (w : ℂ) (hw : w.im < 0) : AnalyticAt ℂ W w :=
    (analyticAt_clog (Or.inl (C.deriv_re w hw))).comp (C.analytic.deriv _ hw)
  have hc : Continuous (fun x => W (z x T)) := continuous_iff_continuousAt.mpr (fun x =>
    (ha _ (show (z x T).im < 0 from neg_lt_zero.mpr hT)).continuousAt.comp
      (f := fun x => z x T) (Complex.equivRealProdCLM.symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousAt)
  obtain ⟨P,hP⟩ := (isCompact_Icc (a := a-d) (b := a+d)).bddAbove_image hc.norm.continuousOn
  let N := P+3*B*T^(1/3:ℝ)
  refine ⟨d,hd,T,hT,Real.exp N,Real.exp_pos _,?_⟩
  intro x t hx ht htT
  let f (s : ℝ) := W (z x s)
  have H (s : ℝ) (hs : 0 < s) : HasDerivAt f (-Complex.I*deriv W (z x s)) s := by
    have H := (ha (z x s) (neg_lt_zero.mpr hs)).differentiableAt.hasDerivAt
    have hline : HasDerivAt (z x) (-Complex.I) s := by
      have he : z x = fun t : ℝ => (x:ℂ)-(t:ℂ)*Complex.I := by
        funext t; apply Complex.ext <;> simp [z]
      rw [he]; simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const Complex.I).const_sub (x:ℂ)
    exact (H.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := z x) s hline
  have hdiff := norm_sub_le_integral_of_norm_deriv_le_of_le
    (f := f) (B := fun s : ℝ => B*s^(-2/3:ℝ)) htT
    (fun s hs => (H s (ht.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (H s (ht.trans hs.1)).differentiableAt.differentiableWithinAt)
    (ae_of_all _ (fun s hst => by rw [(H s (ht.trans hst.1)).deriv]
                                  simpa using hgrad hx (ht.trans hst.1) hst.2.le))
    ((intervalIntegral.intervalIntegrable_rpow' (a := t) (b := T) (r := -2/3) (by norm_num)).const_mul B)
  rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1:ℝ)< -2/3)),
    show (-2/3 : ℝ)+1 = 1/3 by norm_num] at hdiff
  have hxI : x ∈ Icc (a-d) (a+d) := ⟨by linarith [(abs_le.mp hx).1], by linarith [(abs_le.mp hx).2]⟩
  have hp : ‖f T‖ ≤ P := hP (mem_image_of_mem _ hxI)
  have hNorm := norm_sub_norm_le (f t) (f T)
  rw [norm_sub_rev] at hNorm
  have hVal : ‖f t‖ ≤ N := by
    dsimp [N]
    nlinarith [mul_nonneg hB.le (Real.rpow_nonneg ht.le (1/3:ℝ))]
  have hAbs := (Complex.abs_re_le_norm (f t)).trans hVal
  change |(Complex.log (deriv C.F (z x t))).re| ≤ N at hAbs
  rw [Complex.log_re] at hAbs
  have hdpos : 0 < ‖deriv C.F (z x t)‖ := norm_pos_iff.mpr (fun he =>
    (C.deriv_re _ (show (z x t).im < 0 from neg_lt_zero.mpr ht)).ne' (congrArg Complex.re he))
  have HH := abs_le.mp hAbs
  change (Real.exp N)⁻¹ ≤ ‖deriv C.F (z x t)‖ ∧ _
  rw [← Real.exp_neg,← Real.exp_log hdpos]
  exact ⟨Real.exp_le_exp.mpr HH.1,Real.exp_le_exp.mpr HH.2⟩

/-- All sufficiently short compact punctured flank arcs receive the local
stretch bounds until the real boundary. -/
theorem smooth_flank_bounds {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {a : ℝ}, 0 < |a| → |a| ≤ r →
      ∃ d > 0, ∃ T > 0, ∃ M > 0, ∀ {x t : ℝ}, |x-a| ≤ d → 0 < t → t ≤ T →
        M⁻¹ ≤ ‖deriv C.F (⟨x,-t⟩ : ℂ)‖ ∧ ‖deriv C.F (⟨x,-t⟩ : ℂ)‖ ≤ M := by
  obtain ⟨r₁,hr₁,hh⟩ := C.boundary_local_holder hg hs
  obtain ⟨d,hd,hreg⟩ := hs.1
  let X := C.boundaryAbscissa
  have hc : Continuous X := Complex.continuous_re.comp (C.F.continuous.comp Complex.continuous_ofReal)
  have hX0 : X 0 = x₀ := by simp [X,boundaryAbscissa,C.tip,apex]
  obtain ⟨r₂,hr₂,hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc.continuousAt (ball_mem_nhds (X 0) hd))
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro a ha har
  apply C.local_bounded_stretch hg _ (hh ha (har.trans (min_le_left _ _)))
  have hx : |X a - x₀| < d := by
    rw [← hX0]
    exact mem_ball.mp (hB (mem_closedBall_zero_iff.mpr (har.trans (min_le_right _ _))))
  have hne : X a ≠ x₀ := hX0 ▸ C.boundary_strictMono.injective.ne (abs_pos.mp ha)
  have hu : X a ∈ Ioo (x₀-d) x₀ ∪ Ioo x₀ (x₀+d) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact Or.inl ⟨by linarith [(abs_lt.mp hx).1],h⟩
    · exact Or.inr ⟨h,by linarith [(abs_lt.mp hx).2]⟩
  exact (hreg.contDiffAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hu)).of_le (by decide)

theorem compact_flank_bounds {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {K : Set ℝ}, IsCompact K → (∀ x ∈ K, 0 < |x| ∧ |x| ≤ r) →
      ∃ T > 0, ∃ M > 0, ∀ x ∈ K, ∀ t > 0, t ≤ T →
        M⁻¹ ≤ ‖deriv C.F (⟨x,-t⟩ : ℂ)‖ ∧ ‖deriv C.F (⟨x,-t⟩ : ℂ)‖ ≤ M := by
  obtain ⟨r,hr,H⟩ := C.smooth_flank_bounds hg hs
  refine ⟨r,hr,?_⟩
  intro K hK hsub
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1,one_pos,1,one_pos,fun x hx => False.elim hx⟩
  choose d hd T hT M hM hest using fun x : K => H (hsub _ x.2).1 (hsub _ x.2).2
  obtain ⟨s,hcover⟩ := hK.elim_finite_subcover (fun x : K => ball (x:ℝ) (d x))
    (fun _ => isOpen_ball) (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hd _)⟩)
  obtain ⟨x,hx⟩ := hne
  obtain ⟨a,ha,_⟩ := mem_iUnion₂.mp (hcover hx)
  have hn : s.Nonempty := ⟨a,ha⟩
  have ht := (Finset.lt_inf'_iff hn).mpr (fun i _ => hT i)
  have hm := (hM a).trans_le (Finset.le_sup' M ha)
  refine ⟨s.inf' hn T,ht,s.sup' hn M,hm,?_⟩
  intro x hx t ht ht'
  obtain ⟨i,hi,hu⟩ := mem_iUnion₂.mp (hcover hx)
  obtain ⟨hh,h⟩ := hest i (by simpa [Real.dist_eq] using (mem_ball.mp hu).le) ht (ht'.trans (Finset.inf'_le T hi))
  exact ⟨(inv_anti₀ (hM i) (Finset.le_sup' M hi)).trans hh,h.trans (Finset.le_sup' M hi)⟩

end CornerChart
end Muskat.Proof
