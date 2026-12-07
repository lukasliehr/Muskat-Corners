module

public import Muskat.Two.StreamLimit

@[expose] public section

/-! Local square-integrable testing and area-mean bounds for weak gradients. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

theorem lp_two_tendsto {μ : Measure ℂ} {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ z, (f n z-g z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hh := Real.continuous_sqrt.continuousAt.tendsto.comp h
  have he (n) := (toLp2_dist_sq (hf n) hg).symm
  simpa only [Function.comp_def,he,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hh

theorem local_square_norm_tendsto {μ : Measure ℂ} {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (h : Tendsto (fun n => ∫ z, (f n z-g z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, (f n z)^2 ∂μ) atTop (𝓝 (∫ z, (g z)^2 ∂μ)) := by
  simpa only [toLp2_norm_sq] using (lp_two_tendsto hf hg h).norm.pow 2

theorem lp_two_inner_eq {μ : Measure ℂ} {f g : ℂ → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ z, f z*g z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z hz hz'
  rw [hz,hz',Real.inner_apply]

theorem local_square_pair_tendsto {μ : Measure ℂ} {f g : ℕ → ℂ → ℝ} {F G : ℂ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : ∀ n, MemLp (g n) 2 μ) (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (h : Tendsto (fun n => ∫ z, (f n z-F z)^2 ∂μ) atTop (𝓝 0))
    (h' : Tendsto (fun n => ∫ z, (g n z-G z)^2 ∂μ) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f n z*g n z ∂μ) atTop (𝓝 (∫ z,F z*G z ∂μ)) := by
  have hh : Tendsto (fun n => inner ℝ ((hf n).toLp _) ((hg n).toLp _)) atTop (𝓝 (inner ℝ (hF.toLp _) (hG.toLp _))) :=
    (lp_two_tendsto hf hF h).inner (lp_two_tendsto hg hG h')
  simpa only [lp_two_inner_eq] using hh

theorem WeakSpatialGradient.mollified_partials {w : ℂ → ℝ} {D : ℂ → ℂ}
    (hw : WeakSpatialGradient w D) (n : ℕ) :
    spatialD 1 (smoothed w n) = smoothed (fun z => (D z).re) n ∧
    spatialD Complex.I (smoothed w n) = smoothed (fun z => (D z).im) n := by
  let b := (smoothingBump n).normed volume
  have hb : IsTestOn univ b := ⟨(smoothingBump n).contDiff_normed,(smoothingBump n).hasCompactSupport_normed,subset_univ _⟩
  have hL := locallyIntegrable_of_compact_memLp fun K hK => (hw.1 K hK).1
  constructor
  · funext x
    rw [smoothed_spatialD hL,smoothed_eq_moment]
    have h := (hw.2 _ (test_translate hb (-x))).1
    simp only [spatialD_translate] at h
    change -(∫ z, w z*spatialD 1 b (z+ -x)) = ∫ z, (D z).re*b (z+ -x)
    linarith
  · funext x
    rw [smoothed_spatialD hL,smoothed_eq_moment]
    have h := (hw.2 _ (test_translate hb (-x))).2
    simp only [spatialD_translate] at h
    change -(∫ z, w z*spatialD Complex.I b (z+ -x)) = ∫ z, (D z).im*b (z+ -x)
    linarith

theorem gradient_opNorm_bound (f : ℂ → ℝ) (z : ℂ) :
    ‖fderiv ℝ f z‖^2 ≤ 2*((spatialD 1 f z)^2+(spatialD Complex.I f z)^2) := by
  let A := fderiv ℝ f z
  have H (v : ℂ) : A v = v.re*spatialD 1 f z + v.im*spatialD Complex.I f z := by
    have hv : v.re • (1:ℂ)+v.im • Complex.I = v := by simp [Complex.real_smul]
    calc
      _ = A (v.re • 1+v.im • Complex.I) := congrArg _ hv.symm
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul,spatialD,A]
  have h : ‖A‖ ≤ |spatialD 1 f z|+|spatialD Complex.I f z| := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [Real.norm_eq_abs,H,add_mul]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (by simpa only [mul_comm |v.re|] using mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (abs_nonneg (spatialD 1 f z)))
      (by simpa only [mul_comm |v.im|] using mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm v) (abs_nonneg (spatialD Complex.I f z)))
  have hh := mul_self_le_mul_self (norm_nonneg A) h
  change ‖A‖^2 ≤ _
  nlinarith [sq_abs (spatialD 1 f z),sq_abs (spatialD Complex.I f z),sq_nonneg (|spatialD 1 f z|-|spatialD Complex.I f z|)]

/-- Transfer a mean-normalized Poincaré inequality from smooth functions to
all global weak H¹ pairs on a compact set of positive area. -/
theorem WeakSpatialGradient.poincare_of_smooth {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {K : Set ℂ} (hK : IsCompact K) (hpos : 0 < volume.real K) {C : ℝ} (hC : 0 ≤ C)
    (hineq : ∀ f : ℂ → ℝ, ContDiff ℝ 1 f →
      (∫ z in K,(f z-(∫ x in K,f x)/volume.real K)^2) ≤ C*∫ z in K, ‖fderiv ℝ f z‖^2) :
    (∫ z in K,(w z-(∫ x in K,w x)/volume.real K)^2) ≤ 2*C*∫ z in K, ((D z).re^2+(D z).im^2) := by
  let μ := (volume : Measure ℂ).restrict K
  let M := volume.real K
  have hp : 0 < M := hpos
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let f := smoothed w
  have hW (K : Set ℂ) (hK : IsCompact K) : MemLp w 2 (volume.restrict K) := (hw.1 K hK).1
  have hs (n) : ContDiff ℝ ∞ (f n) := smoothed_smooth (locallyIntegrable_of_compact_memLp hW) n
  have hi (n) : MemLp (f n) 2 μ := compact_memLp_of_continuous (hs n).continuous hK
  have hlim := mollifier_local_square hW hK
  have hD (A : ℂ →L[ℝ] ℝ) (K : Set ℂ) (hK : IsCompact K) :
      MemLp (fun z => A (D z)) 2 (volume.restrict K) := (hw.1 K hK).2.continuousLinearMap_comp A
  have hmain (n) : (∫ z, (f n z-(∫ z in K,f n z)/M)^2 ∂μ) ≤ 2*C*
      ((∫ z, (smoothed (fun y => (D y).re) n z)^2 ∂μ)+(∫ z, (smoothed (fun y => (D y).im) n z)^2 ∂μ)) := by
    have h := hineq (f n) ((hs n).of_le (by decide))
    apply h.trans
    have h₁ := (hs n).continuous_fderiv (by simp)
    have h₂ (e : ℂ) : Continuous (spatialD e (f n)) := h₁.clm_apply continuous_const
    have h' := integral_mono (((h₁.norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hK))
      ((((h₂ 1).pow 2).add ((h₂ Complex.I).pow 2) |>.continuousOn.integrableOn_compact (μ := volume) hK).const_mul 2)
      (gradient_opNorm_bound (f n))
    have hadd := integral_add (((h₂ 1).pow 2).continuousOn.integrableOn_compact (μ := volume) hK)
      (((h₂ Complex.I).pow 2).continuousOn.integrableOn_compact (μ := volume) hK)
    simp only [Pi.pow_apply] at hadd
    change (∫ z, ‖fderiv ℝ (f n) z‖^2 ∂μ) ≤ ∫ z, 2*((spatialD 1 (f n) z)^2 + (spatialD Complex.I (f n) z)^2) ∂μ at h'
    rw [integral_const_mul] at h'
    change _ = _ at hadd
    have he := hw.mollified_partials n
    change spatialD 1 (f n) = _ ∧ spatialD Complex.I (f n) = _ at he
    dsimp only [μ]
    dsimp only [μ] at h'
    rw [hadd,he.1,he.2] at h'
    nlinarith [mul_le_mul_of_nonneg_left h' hC]
  have hm (v : ℂ → ℝ) (hv : MemLp v 2 μ) :
      (∫ z, (v z-(∫ z in K,v z)/M)^2 ∂μ) = (∫ z, v z^2 ∂μ) - (∫ z,v z ∂μ)^2/M := by
    let m := (∫ z in K,v z)/M
    have he (z : ℂ) : (v z-m)^2 = v z^2 - 2*m*v z + m^2 := by ring
    have h₀ := hv.integrable (by norm_num)
    have ha := integral_add (hv.integrable_sq.sub (h₀.const_mul (2*m))) (integrable_const (m^2))
    simp only [Pi.sub_apply] at ha
    change (∫ z, (v z-m)^2 ∂μ) = _
    simp only [he,ha,integral_sub hv.integrable_sq (h₀.const_mul _),integral_const_mul,integral_const,smul_eq_mul]
    rw [show μ.real univ = M from measureReal_restrict_apply_univ _]
    change (∫ z,v z^2 ∂μ) -2*m*(∫ z,v z ∂μ) +M*m^2 = _
    change (∫ z,v z^2 ∂μ) -2*((∫ z,v z ∂μ)/M)*(∫ z,v z ∂μ) +M*((∫ z,v z ∂μ)/M)^2 = _
    field_simp [hp.ne']; ring
  have hmean : Tendsto (fun n => ∫ z,f n z ∂μ) atTop (𝓝 (∫ z,w z ∂μ)) := by
    have h := local_square_pair_tendsto hi (fun _ => memLp_const (μ := μ) (1:ℝ)) (hW K hK)
      (memLp_const (μ := μ) (1:ℝ)) hlim (by simp)
    simpa only [mul_one] using h
  have hvar := (local_square_norm_tendsto hi (hW K hK) hlim).sub ((hmean.pow 2).div_const M)
  simp_rw [hm _ (hi _)] at hmain
  have hdlim (A : ℂ →L[ℝ] ℝ) := local_square_norm_tendsto
    (fun n => compact_memLp_of_continuous (smoothed_smooth (locallyIntegrable_of_compact_memLp (hD A)) n).continuous hK)
    (hD A K hK) (mollifier_local_square (hD A) hK)
  have hsum := integral_add (hD Complex.reCLM K hK).integrable_sq (hD Complex.imCLM K hK).integrable_sq
  simp only [Complex.reCLM_apply,Complex.imCLM_apply] at hsum
  rw [hm _ (hW K hK),hsum]
  exact le_of_tendsto_of_tendsto' hvar (((hdlim Complex.reCLM).add (hdlim Complex.imCLM)).const_mul _) hmain

/-- Area-mean disk Poincaré for actual weak H¹ pairs. -/
theorem WeakSpatialGradient.diskPoincare {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ z in closedBall c R, (w z-diskMean w c R)^2) ≤ 32*R^2*
      ∫ z in closedBall c R, ((D z).re^2+(D z).im^2) := by
  rw [show 32*R^2 = 2*(16*R^2) by ring]
  apply hw.poincare_of_smooth (isCompact_closedBall _ _) _ (by positivity)
    (fun f hf => diskPoincare_smooth hf c hR)
  simp [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_ofReal hR.le,pow_pos hR,Real.pi_pos]

end Muskat.Two
