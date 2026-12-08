import Muskat.Two.Caccioppoli

/-! Scale-invariant annular Poincaré bounds. Angular and radial coordinates
pull each annulus back onto one fixed compact convex rectangle. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

def shell (c : ℂ) (R : ℝ) : Set ℂ := {z | ‖z-c‖ ∈ Icc R (2*R)}

theorem shell_measurable (c : ℂ) (R : ℝ) : MeasurableSet (shell c R) :=
  ((continuous_id.sub continuous_const).norm.measurable measurableSet_Icc)

theorem shell_compact (c : ℂ) (R : ℝ) : IsCompact (shell c R) := by
  apply (isCompact_closedBall c (2*R)).of_isClosed_subset
    (isClosed_Icc.preimage (continuous_id.sub continuous_const).norm)
  intro z hz
  exact (mem_closedBall_iff_norm.mpr hz.2)

private def polarBox := Complex.measurableEquivRealProd ⁻¹' (Icc (1:ℝ) 2 ×ˢ Icc (-Real.pi) Real.pi)

private def unitPolar (z : ℂ) : ℂ := circleMap 0 z.re z.im

private def polarPoint (c : ℂ) (R : ℝ) (z : ℂ) : ℂ := c + R • unitPolar z

private theorem unitPolar_smooth : ContDiff ℝ ∞ unitPolar := by
  have hre : ContDiff ℝ ∞ (fun z : ℂ => (z.re:ℂ)) := Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ => (z.im:ℂ)) := Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  unfold unitPolar circleMap
  fun_prop

private theorem polarBox_compact : IsCompact polarBox :=
  Complex.equivRealProdCLM.toHomeomorph.isCompact_preimage.mpr (isCompact_Icc.prod isCompact_Icc)

private theorem polarBox_convex : Convex ℝ polarBox :=
  (convex_Icc 1 (2:ℝ)).prod (convex_Icc (-Real.pi) Real.pi) |>.linear_preimage Complex.equivRealProdCLM.toLinearMap

private theorem polarBox_mass : volume.real polarBox = 2*Real.pi := by
  rw [measureReal_def,polarBox,Complex.volume_preserving_equiv_real_prod.measure_preimage
    (measurableSet_Icc.prod measurableSet_Icc).nullMeasurableSet,Measure.volume_eq_prod,Measure.prod_prod]
  simp [Real.volume_Icc,two_mul,Real.pi_pos.le]; norm_num

private theorem polarBox_bounded : polarBox ⊆ closedBall (0 : ℂ) (2+Real.pi) := by
  intro z hz
  obtain ⟨hx,hy⟩ : z.re ∈ Icc (1:ℝ) 2 ∧ z.im ∈ Icc (-Real.pi) Real.pi := hz
  apply mem_closedBall_zero_iff.mpr
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  exact add_le_add (by simpa only [abs_of_pos (zero_lt_one.trans_le hx.1)] using hx.2) (abs_le.mpr hy)

private theorem unit_shell_integral (g : ℂ → ℝ) :
    (∫ z in shell 0 1, g z) = ∫ p in polarBox, p.re*g (unitPolar p) := by
  let A := shell (0:ℂ) 1
  let P := Icc (1:ℝ) 2 ×ˢ Icc (-Real.pi) Real.pi
  let T := Ioo (-Real.pi) Real.pi
  let B := Icc (1:ℝ) 2 ×ˢ T
  have hB : MeasurableSet B := measurableSet_Icc.prod measurableSet_Ioo
  let F (z : ℝ × ℝ) := z.1*g (circleMap 0 z.1 z.2)
  have he (v : ℝ × ℝ) (hv : v ∈ Ioi 0 ×ˢ T) :
      v.1 • A.indicator g (Complex.polarCoord.symm v) = B.indicator F v := by
    have hpos : 0 < v.1 := hv.1
    have mem : Complex.polarCoord.symm v ∈ A ↔ v.1 ∈ Icc (1:ℝ) 2 := by
      simp only [A,shell,mem_setOf_eq,sub_zero,Complex.norm_polarCoord_symm,abs_of_pos hpos,mul_one]
    have hpol : Complex.polarCoord.symm v = circleMap 0 v.1 v.2 := by simp [circleMap,Complex.exp_mul_I]
    by_cases h : v.1 ∈ Icc (1:ℝ) 2
    · rw [indicator_of_mem (mem.mpr h),indicator_of_mem (show v ∈ B from ⟨h,hv.2⟩),hpol]
      rfl
    · simp only [indicator_of_notMem (mem.not.mpr h),indicator_of_notMem (show v ∉ B from fun hh => h hh.1),smul_zero]
  have hsub : B ⊆ Ioi 0 ×ˢ T := fun _ h => ⟨zero_lt_one.trans_le h.1.1,h.2⟩
  have hp : (volume : Measure (ℝ × ℝ)).restrict B = volume.restrict P := by
    rw [Measure.volume_eq_prod,← Measure.prod_restrict,← Measure.prod_restrict,restrict_Ioo_eq_restrict_Icc]
  have hmap := Complex.volume_preserving_equiv_real_prod.restrict_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding P
  change (∫ z in A,g z) = _
  rw [← integral_indicator (shell_measurable _ _),← Complex.integral_comp_polarCoord_symm (A.indicator g)]
  change (∫ v in Ioi 0 ×ˢ T,v.1 • A.indicator g (Complex.polarCoord.symm v)) = _
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,integral_indicator hB,
    Measure.restrict_restrict hB,inter_eq_left.mpr hsub,hp]
  exact (hmap.integral_comp Complex.measurableEquivRealProd.measurableEmbedding F).symm

/-- Polar substitution with 1 ≤ ρ ≤ 2 after recentering and dilation. -/
private theorem shell_integral (g : ℂ → ℝ) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ z in shell c R, g z) = R^2*∫ p in polarBox, p.re*g (polarPoint c R p) := by
  let A := shell c R
  let F := A.indicator g
  let G (z : ℂ) := g (c+R • z)
  have hA : MeasurableSet A := shell_measurable c R
  have h₀ := shell_measurable (0:ℂ) 1
  have he (z : ℂ) : F (c+R • z) = (shell 0 1).indicator G z := by
    have hh : c+R • z ∈ A ↔ z ∈ shell 0 1 := by
      simp only [A,shell,mem_setOf_eq,add_sub_cancel_left,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hR,
        mem_Icc,mul_one]
      constructor
      · intro h
        constructor
        · exact (mul_le_mul_iff_right₀ hR).mp (by simpa using h.1)
        · exact (mul_le_mul_iff_right₀ hR).mp (by simpa [mul_comm R (2:ℝ)] using h.2)
      · intro h; exact ⟨by simpa using mul_le_mul_of_nonneg_left h.1 hR.le,
          by simpa [mul_comm R (2:ℝ)] using mul_le_mul_of_nonneg_left h.2 hR.le⟩
    by_cases h : z ∈ shell 0 1
    · exact (indicator_of_mem (hh.mpr h) g).trans (indicator_of_mem h G).symm
    · exact (indicator_of_notMem (hh.not.mpr h) g).trans (indicator_of_notMem h G).symm
  have ht := volume.integral_comp_smul_of_nonneg (fun z => F (c+z)) R (hR := hR.le)
  simp_rw [he] at ht
  simp only [Complex.finrank_real_complex,smul_eq_mul,integral_indicator h₀,integral_add_left_eq_self F c,F,
    integral_indicator hA,unit_shell_integral G] at ht
  change (∫ z in A,g z) = R^2*∫ p in polarBox,p.re*G (unitPolar p)
  rw [ht,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),one_mul]

private theorem mean_minimizes {K : Set ℂ} (hK : IsCompact K) (hp : 0 < volume.real K)
    {f : ℂ → ℝ} (hf : MemLp f 2 (volume.restrict K)) (m : ℝ) :
    (∫ z in K, (f z-(∫ y in K,f y)/volume.real K)^2) ≤ ∫ z in K,(f z-m)^2 := by
  let μ := (volume : Measure ℂ).restrict K
  let M := volume.real K
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let F := ∫ z in K,f z
  have he (a : ℝ) : (∫ z in K,(f z-a)^2) = (∫ z in K,f z^2)-2*a*F+M*a^2 := by
    have hi := hf.integrable (by norm_num)
    have hh := integral_add (hf.integrable_sq.sub (hi.const_mul (2*a))) (integrable_const (a^2))
    simp only [Pi.sub_apply] at hh
    simp only [show ∀ z, (f z-a)^2 = f z^2-2*a*f z+a^2 by intro z; ring,hh,
      integral_sub hf.integrable_sq (hi.const_mul (2*a)),integral_const_mul,integral_const,
      measureReal_restrict_apply_univ,smul_eq_mul,M,F]
  rw [he,he]
  change _ ≤ (∫ z in K,f z^2) - 2*m*F+M*m^2
  have hM : 0 < M := hp
  have hx : F/M*M = F := div_mul_cancel₀ _ hM.ne'
  change (∫ z in K,f z^2)-2*(F/M)*F+M*(F/M)^2 ≤ _
  nlinarith [mul_nonneg hM.le (sq_nonneg (m-F/M)),congrArg (fun x : ℝ => m*x) hx,
    congrArg (fun x : ℝ => (F/M)*x) hx]

/-- The area of the annulus is positive at every positive radius. -/
theorem shell_area_pos (c : ℂ) {R : ℝ} (hR : 0 < R) : 0 < volume.real (shell c R) := by
  have hh := shell_integral (fun _ => (1:ℝ)) c hR
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hh
  rw [hh]
  apply mul_pos (sq_pos_of_pos hR)
  have he : (∫ p in polarBox, (1:ℝ)) ≤ ∫ p in polarBox,p.re := by
    apply setIntegral_mono_on (integrableOn_const polarBox_compact.measure_lt_top.ne)
      (Complex.continuous_re.continuousOn.integrableOn_compact polarBox_compact) polarBox_compact.measurableSet
    exact fun _ hp => hp.1.1
  simpa only [setIntegral_const,smul_eq_mul,mul_one,polarBox_mass] using
    (show 0 < (∫ p in polarBox,(1:ℝ)) by simp [smul_eq_mul,polarBox_mass,Real.pi_pos]).trans_le he

/-- A single constant controls the mean-normalized Poincaré inequality on all
translated and dilated annuli. It depends only on the fixed polar rectangle. -/
theorem annularPoincare_smooth :
    ∃ C > 0, ∀ {w : ℂ → ℝ}, ContDiff ℝ 1 w → ∀ c : ℂ, ∀ R > 0,
      let A := shell c R
      (∫ z in A, (w z-(∫ x in A, w x)/volume.real A)^2) ≤ C*R^2*∫ z in A, ‖fderiv ℝ w z‖^2 := by
  obtain ⟨B₀,hB₀⟩ := polarBox_compact.exists_bound_of_continuousOn
    (unitPolar_smooth.continuous_fderiv (by simp)).continuousOn
  let B := |B₀|+1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB (p) (hp : p ∈ polarBox) : ‖fderiv ℝ unitPolar p‖ ≤ B :=
    (hB₀ p hp).trans ((le_abs_self B₀).trans (by dsimp [B]; linarith))
  let L := 2+Real.pi
  have hL : 0 < L := by dsimp [L]; positivity
  let C := 32*L^2*B^2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro w hw c R hR
  let A := shell c R
  let P := polarPoint c R
  let W := w ∘ P
  have hP : ContDiff ℝ 1 P := contDiff_const.add ((contDiff_const (c := R)).smul (unitPolar_smooth.of_le (by decide)))
  have hW := hw.comp hP
  let m := (∫ p in polarBox,W p)/volume.real polarBox
  let H (z : ℂ) := ‖fderiv ℝ w z‖^2
  have hc : Continuous H := (hw.continuous_fderiv (by decide)).norm.pow 2
  have hE := convexPoincare_smooth hW polarBox_compact polarBox_convex (by rw [polarBox_mass]; positivity)
    hL polarBox_bounded
  have hbound (p : ℂ) (hp : p ∈ polarBox) : ‖fderiv ℝ W p‖^2 ≤ R^2*B^2*H (P p) := by
    have hh := ((hw.differentiable (by decide) (P p)).hasFDerivAt.comp p
      (((unitPolar_smooth.differentiable (by simp) p).hasFDerivAt.const_smul R).const_add c)).fderiv
    change fderiv ℝ W p = (fderiv ℝ w (P p)).comp (R • fderiv ℝ unitPolar p) at hh
    rw [hh]
    have h := (fderiv ℝ w (P p)).opNorm_comp_le (R • fderiv ℝ unitPolar p)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR] at h
    have h' := h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hB p hp) hR.le) (norm_nonneg _))
    exact ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr h').trans_eq (by dsimp [H]; ring)
  have hFi : IntegrableOn (fun p => (W p-m)^2) polarBox :=
    ((hW.continuous.sub continuous_const).pow 2).continuousOn.integrableOn_compact polarBox_compact
  have hFip : IntegrableOn (fun p : ℂ => p.re*(W p-m)^2) polarBox :=
    (Complex.continuous_re.mul ((hW.continuous.sub continuous_const).pow 2)).continuousOn.integrableOn_compact polarBox_compact
  have hcir : (∫ z in A, (w z-m)^2) ≤ R^2*2*(∫ p in polarBox,(W p-m)^2) := by
    rw [shell_integral _ _ hR,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← integral_const_mul]
    exact setIntegral_mono_on hFip (hFi.const_mul 2) polarBox_compact.measurableSet
      (fun p hp => mul_le_mul_of_nonneg_right hp.1.2 (sq_nonneg _))
  have hi := (hc.comp hP.continuous).continuousOn.integrableOn_compact (μ := volume) polarBox_compact
  have hgrad := setIntegral_mono_on (((hW.continuous_fderiv (by decide)).norm.pow 2).continuousOn.integrableOn_compact
    (μ := volume) polarBox_compact) (hi.const_mul (R^2*B^2)) polarBox_compact.measurableSet hbound
  rw [integral_const_mul] at hgrad
  change (∫ p in polarBox,‖fderiv ℝ W p‖^2) ≤ (R^2*B^2)*(∫ p in polarBox,H (P p)) at hgrad
  have hfinal : R^2*(∫ p in polarBox,H (P p)) ≤ ∫ z in A,H z := by
    rw [shell_integral _ _ hR]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hci : IntegrableOn (fun p : ℂ => p.re*H (P p)) polarBox :=
      (Complex.continuous_re.mul (hc.comp hP.continuous)).continuousOn.integrableOn_compact polarBox_compact
    apply setIntegral_mono_on hi hci polarBox_compact.measurableSet
    intro p hp
    exact le_mul_of_one_le_left (sq_nonneg _) hp.1.1
  have hmin := mean_minimizes (shell_compact c R) (shell_area_pos c hR)
    (compact_memLp_of_continuous hw.continuous (shell_compact c R)) m
  apply hmin.trans (hcir.trans ?_)
  change R^2*2*(∫ p in polarBox,(W p-m)^2) ≤ C*R^2*(∫ z in A,H z)
  calc
    _ ≤ R^2*2*(16*L^2*(∫ p in polarBox,‖fderiv ℝ W p‖^2)) := by gcongr
    _ ≤ R^2*2*(16*L^2*((R^2*B^2)*(∫ p in polarBox,H (P p)))) := by gcongr
    _ = C*R^2*(R^2*∫ p in polarBox,H (P p)) := by dsimp [C]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfinal (by positivity)

/-- The area-mean annular inequality for arbitrary weak H¹ representatives. -/
theorem annularPoincare :
    ∃ C > 0, ∀ {w : ℂ → ℝ} {D : ℂ → ℂ}, WeakSpatialGradient w D → ∀ c : ℂ, ∀ R > 0,
      let A := shell c R
      (∫ z in A,(w z-(∫ x in A,w x)/volume.real A)^2) ≤ C*R^2*
        ∫ z in A, ((D z).re^2+(D z).im^2) := by
  obtain ⟨C,hC,hs⟩ := annularPoincare_smooth
  refine ⟨2*C,by positivity,?_⟩
  intro w D hw c R hR
  dsimp only
  rw [show 2*C*R^2 = 2*(C*R^2) by ring]
  exact hw.poincare_of_smooth (shell_compact c R) (shell_area_pos c hR) (by positivity)
    (fun f hf => hs hf c R hR)

end Muskat.Two
