module

public import Muskat.Two.HarmonicAverage
public import Muskat.Two.VelocityResidual
public import Muskat.Two.Dissipation

@[expose] public section

/-! Expanding averages of the two kinds of terms in the harmonic discrepancy. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

/-- An expanding spatial mean of a compact test moment is controlled by the
L¹ mass of the field on the disk enlarged by the radius of the test support. -/
theorem norm_mean_testMoment_le {u φ : ℂ → ℝ} (hu : LocallyIntegrable u) (hφ : IsTestOn univ φ)
    {A R : ℝ} (hA : ∀ x ∈ tsupport φ, ‖x‖ < A) (hR : 0 < R) :
    ‖∫ z, meanWeight z * testMoment u φ (R • z)‖ ≤
      ((R^2)⁻¹ * (∫ y, ‖φ y‖)) * ∫ y in Metric.ball 0 (R+A), ‖u y‖ := by
  let B := Metric.ball (0 : ℂ) (R+A)
  let F (p : ℂ × ℂ) := meanWeight p.1 * (u p.2 * φ (p.2+R • p.1))
  have hB : MeasurableSet B := measurableSet_ball
  have hui : IntegrableOn u B :=
    (hu.integrableOn_isCompact (isCompact_closedBall _ _)).mono_set Metric.ball_subset_closedBall
  have huB : IntegrableOn (fun y => ‖u y‖) B := hui.norm
  obtain ⟨C,hC⟩ := hφ.2.1.exists_bound_of_continuous hφ.1.continuous
  have hκ := meanWeight_smooth.continuous.integrable_of_hasCompactSupport (μ := volume) meanWeight_compact
  have hφi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  have hout (z y : ℂ) (hy : y ∉ B) : F (z,y) = 0 := by
    by_cases hz : 1 ≤ ‖z‖
    · simp [F,meanWeight_off hz]
    · have hp : y+R • z ∉ tsupport φ := by
        intro hh
        have h₁ := hA _ hh
        have h₂ : ‖R • z‖ ≤ R := by
          rw [norm_smul,Real.norm_eq_abs,abs_of_pos hR]
          exact mul_le_of_le_one_right hR.le (le_of_not_ge hz)
        have h₃ := norm_sub_le (y+R • z) (R • z)
        rw [add_sub_cancel_right] at h₃
        exact hy (mem_ball_zero_iff.mpr (by linarith))
      simp only [F,image_eq_zero_of_notMem_tsupport hp,mul_zero]
  have hi : Integrable F (volume.prod volume) := by
    have major := hκ.norm.mul_prod ((huB.integrable_indicator hB).mul_const C)
    apply major.mono'
    · have hm : Continuous (fun p : ℂ × ℂ => φ (p.2+R • p.1)) :=
        hφ.1.continuous.comp (continuous_snd.add ((continuous_const (y := R)).smul continuous_fst))
      exact (meanWeight_smooth.continuous.measurable.comp measurable_fst).aestronglyMeasurable.mul
        (hu.aestronglyMeasurable.comp_snd.mul hm.aestronglyMeasurable)
    · filter_upwards with ⟨z,y⟩
      by_cases hy : y ∈ B
      · simp only [F,norm_mul,indicator_of_mem hy]
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _)
      · rw [hout z y hy]
        simp [hy]
  have hF (z : ℂ) : (∫ y, F (z,y)) = meanWeight z * testMoment u φ (R • z) := by
    simp only [F,testMoment,integral_const_mul]
  let M := (R^2)⁻¹ * (∫ y, ‖φ y‖)
  have he (y : ℂ) : (∫ z, ‖φ (y+R • z)‖) = M := by
    have hh := volume.integral_comp_smul_of_nonneg (fun z : ℂ => ‖φ (y+z)‖) R (hR := hR.le)
    rw [integral_add_left_eq_self (fun z => ‖φ z‖) y] at hh
    simpa only [M,Complex.finrank_real_complex,smul_eq_mul] using hh
  have hmajor : ∀ᵐ y : ℂ, ‖∫ z, F (z,y)‖ ≤ M * B.indicator (fun y => ‖u y‖) y := by
    filter_upwards [hi.prod_left_ae] with y hyi
    by_cases hy : y ∈ B
    · rw [indicator_of_mem hy,mul_comm M,← he y,← integral_const_mul]
      apply (norm_integral_le_integral_norm _).trans
      have hp : Integrable (fun z : ℂ => ‖φ (y+R • z)‖) := by
        have hc : Continuous (fun z : ℂ => ‖φ (y+R • z)‖) := (hφ.1.continuous.comp (continuous_const.add ((continuous_const (y := R)).smul continuous_id))).norm
        apply hc.integrable_of_hasCompactSupport
        have hh := hφ.2.1.norm.comp_homeomorph (Homeomorph.addLeft y)
        exact hh.comp_homeomorph (Homeomorph.smul (Units.mk0 R hR.ne'))
      apply integral_mono hyi.norm (hp.const_mul _)
      intro z
      simp only [F,norm_mul,Real.norm_eq_abs (meanWeight z),abs_of_nonneg (meanWeight_nonneg _)]
      exact mul_le_of_le_one_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (meanWeight_le_one _)
    · simp [hy,hout _ _ hy]
  simp_rw [← hF]
  rw [← integral_prod F hi,integral_prod_symm F hi]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ y, M * B.indicator (fun y => ‖u y‖) y :=
      integral_mono_ae hi.integral_prod_right.norm ((huB.integrable_indicator hB).const_mul M) hmajor
    _ = _ := by rw [integral_const_mul,integral_indicator hB]

/-- A field with disk L¹ mass O(R^(1+a)), a<1, has vanishing expanding
averages after pairing with any translated compact test. -/
theorem mean_testMoment_tendsto_zero {u φ : ℂ → ℝ} (hu : LocallyIntegrable u) (hφ : IsTestOn univ φ)
    {C a : ℝ} (hC : 0 ≤ C) (ha : 0 ≤ a) (ha' : a < 1)
    (huB : ∀ R ≥ 1, (∫ y in Metric.ball 0 R, ‖u y‖) ≤ C*R^(1+a)) :
    Tendsto (fun n : ℕ => ∫ z, meanWeight z * testMoment u φ ((n+1 : ℝ) • z)) atTop (𝓝 0) := by
  obtain ⟨A,hA,hbound⟩ := hφ.2.1.isBounded.exists_pos_norm_lt
  let R (n : ℕ) : ℝ := n+1
  let m := ∫ y, ‖φ y‖
  have hm : 0 ≤ m := integral_nonneg (fun _ => norm_nonneg _)
  let D := m*C*(1+A)^(1+a)
  have he (n : ℕ) : ‖∫ z, meanWeight z * testMoment u φ (R n • z)‖ ≤ D*(R n)^(a-1) := by
    have hR : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hp := zero_lt_one.trans_le hR
    have h₁ := norm_mean_testMoment_le hu hφ hbound hp
    apply h₁.trans
    have h₂ := huB (R n+A) (by linarith)
    have h₃ : R n+A ≤ (1+A)*R n := by nlinarith
    calc
      _ ≤ ((R n)^2)⁻¹*m * (C*((1+A)*R n)^(1+a)) := by gcongr; exact h₂.trans (by gcongr)
      _ = _ := by
        dsimp only [D]
        rw [Real.mul_rpow (by linarith) hp.le]
        have hpow : ((R n)^2)⁻¹ * (R n)^(1+a) = (R n)^(a-1) := by
          rw [← Real.rpow_two,← Real.rpow_neg hp.le,← Real.rpow_add hp]; congr 1; ring
        rw [← hpow]
        ring
  apply squeeze_zero_norm' (.of_forall he)
  have hlim : Tendsto R atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  simpa using ((tendsto_rpow_neg_atTop (sub_pos.mpr ha')).comp hlim).const_mul D

/-- Sublinear growth survives convolution with a fixed compact test,
uniformly on the rescaled unit disk. -/
theorem testMoment_blowdown {w φ : ℂ → ℝ} (hφ : IsTestOn univ φ)
    (hsub : ∀ B : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) => w ((n+1 : ℝ) • z)/(n+1 : ℝ))
      (fun _ => 0) atTop (Metric.closedBall 0 B)) :
    TendstoUniformlyOn (fun (n : ℕ) (z : ℂ) => testMoment w φ ((n+1 : ℝ) • z)/(n+1 : ℝ))
      (fun _ => 0) atTop (Metric.closedBall 0 1) := by
  obtain ⟨A,hA,hbound⟩ := hφ.2.1.isBounded.exists_pos_norm_lt
  let m := ∫ y, ‖φ y‖
  have hm : 0 ≤ m := integral_nonneg fun _ => norm_nonneg _
  have hi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  let δ := ε/(1+m)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hsub (A+1)) δ hδ] with n hn
  intro z hz
  let R : ℝ := n+1
  have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hR
  change dist 0 (testMoment w φ (R • z)/R) < ε
  rw [dist_zero_left,testMoment,← integral_div]
  have hint (y : ℂ) : ‖w y * φ (y+R • z) / R‖ ≤ δ*‖φ (y+R • z)‖ := by
    by_cases h : φ (y+R • z) = 0
    · simp only [h,mul_zero,zero_div,norm_zero,le_refl]
    · have h₁ := hbound _ (subset_tsupport _ h)
      have h₂ : ‖z‖ ≤ 1 := by simpa using hz
      have h₃ := norm_sub_le (y+R • z) (R • z)
      rw [add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hp] at h₃
      have hh : R⁻¹ • y ∈ Metric.closedBall (0 : ℂ) (A+1) := by
        rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),
          inv_mul_eq_div,div_le_iff₀ hp]
        nlinarith [mul_nonneg (sub_nonneg.mpr hR) hA.le,
          mul_le_mul_of_nonneg_left h₂ hp.le]
      have ht := hn _ hh
      change dist 0 (w (R • (R⁻¹ • y))/R) < δ at ht
      simp only [dist_zero_left,smul_smul,mul_inv_cancel₀ hp.ne',one_smul] at ht
      rw [show w y * φ (y+R • z) / R = (w y/R)*φ (y+R • z) by ring,norm_mul]
      exact mul_le_mul_of_nonneg_right ht.le (norm_nonneg _)
  have hM : Integrable (fun y : ℂ => δ*‖φ (y+R • z)‖) := by
    exact (hi.norm.comp_add_right (R • z)).const_mul _
  calc
    _ ≤ ∫ y, δ*‖φ (y+R • z)‖ := norm_integral_le_of_norm_le hM (.of_forall hint)
    _ = δ*m := by rw [integral_const_mul,integral_add_right_eq_self (fun y => ‖φ y‖)]
    _ < ε := by dsimp [δ]; rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity)]; linarith

/-- Integration by parts in the expanding mean moves the derivative of a
test moment onto the averaging weight and produces the inverse radius. -/
theorem weighted_derivativeMoment {w φ : ℂ → ℝ} (hw : LocallyIntegrable w)
    (hφ : IsTestOn univ φ) (e : ℂ) {R : ℝ} (hr : 0 < R) :
    (∫ z, meanWeight z * testMoment w (spatialD e φ) (R • z)) =
      -(∫ z, spatialD e meanWeight z * (testMoment w φ (R • z)/R)) := by
  let Q (z : ℂ) := testMoment w φ (R • z)/R
  have hψ := spatialD_test hφ e
  have hQ : ContDiff ℝ ∞ Q :=
    ((testMoment_smooth hw hφ).comp ((contDiff_const (c := R)).smul contDiff_id)).div_const R
  have hD (z : ℂ) : fderiv ℝ Q z e = testMoment w (spatialD e φ) (R • z) := by
    have hh := ((testMoment_smooth hw hφ).differentiable (by simp) (R • z)).hasFDerivAt.comp z
      ((hasFDerivAt_id z).const_smul R)
    have hq := (hh.const_smul R⁻¹).fderiv
    have he : Q = fun x => R⁻¹ • testMoment w φ (R • x) := by
      funext x; simp [Q,div_eq_mul_inv,mul_comm]
    rw [he]
    change fderiv ℝ (R⁻¹ • (testMoment w φ ∘ HSMul.hSMul R)) z e = _
    rw [hq]
    simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,
      map_smul,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
    exact congrFun (testMoment_spatialD hw hφ e) _
  have hWeight : IsTestOn univ meanWeight := ⟨meanWeight_smooth,meanWeight_compact,subset_univ _⟩
  have hWeight' := spatialD_test hWeight e
  have hleft : Integrable (fun z => spatialD e meanWeight z * Q z) :=
    (hWeight'.1.continuous.mul hQ.continuous).integrable_of_hasCompactSupport hWeight'.2.1.mul_right
  have hright : Integrable (fun z => meanWeight z * fderiv ℝ Q z e) :=
    (meanWeight_smooth.continuous.mul ((hQ.continuous_fderiv (by simp)).clm_apply (continuous_const (y := e)))).integrable_of_hasCompactSupport
      meanWeight_compact.mul_right
  have hboth : Integrable (fun z => meanWeight z * Q z) :=
    (meanWeight_smooth.continuous.mul hQ.continuous).integrable_of_hasCompactSupport meanWeight_compact.mul_right
  simpa only [hD,Q,spatialD] using integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := meanWeight) (g := Q) (v := e) hleft hright hboth
    (fun z _ => meanWeight_smooth.differentiable (by simp) z)
    (fun z _ => hQ.differentiable (by simp) z)

theorem mean_derivativeMoment_tendsto_zero {w φ : ℂ → ℝ} (hw : LocallyIntegrable w)
    (hφ : IsTestOn univ φ) (e : ℂ)
    (hsub : ∀ B : ℝ, TendstoUniformlyOn
      (fun (n : ℕ) (z : ℂ) => w ((n+1 : ℝ) • z)/(n+1 : ℝ))
      (fun _ => 0) atTop (Metric.closedBall 0 B)) :
    Tendsto (fun n : ℕ => ∫ z, meanWeight z * testMoment w (spatialD e φ) ((n+1:ℝ) • z))
      atTop (𝓝 0) := by
  let k := spatialD e meanWeight
  let F (n : ℕ) (z : ℂ) := testMoment w φ ((n+1:ℝ) • z)/(n+1:ℝ)
  let R (n : ℕ) : ℝ := n+1
  have hu := testMoment_blowdown hφ hsub
  change TendstoUniformlyOn F (fun _ => 0) atTop (Metric.closedBall 0 1) at hu
  have hWeight : IsTestOn univ meanWeight := ⟨meanWeight_smooth,meanWeight_compact,subset_univ _⟩
  have hk := spatialD_test hWeight e
  have hkc : Continuous k := hk.1.continuous
  have hki : Integrable k := hkc.integrable_of_hasCompactSupport hk.2.1
  have hs : Function.support k ⊆ Metric.closedBall 0 1 :=
    (subset_tsupport _).trans ((spatialD_tsupport_subset e _).trans meanWeight_support)
  have hc (n : ℕ) : Continuous (F n) := by
    unfold F
    exact ((testMoment_smooth hw hφ).continuous.comp ((continuous_const (y := R n)).smul continuous_id)).div_const _
  have ht := tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (F := fun n z => k z*F n z) (f := fun _ => (0 : ℝ)) (fun z => ‖k z‖)
    (.of_forall fun n => (hkc.mul (hc n)).aestronglyMeasurable)
    (by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one] with n hn
      apply Eventually.of_forall
      intro z
      by_cases hz : k z = 0
      · simp [hz]
      · have hb := hn z (hs hz)
        rw [dist_zero_left] at hb
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) hb.le)
    hki.norm (by
      apply Eventually.of_forall
      intro z
      by_cases hz : k z = 0
      · simp [hz]
      · simpa only [mul_zero] using (hu.tendsto_at (hs hz)).const_mul (k z))
  have he (n : ℕ) := weighted_derivativeMoment hw hφ e (R := n+1) (by positivity)
  simp_rw [he]
  simpa only [integral_zero,neg_zero] using ht.neg

end Muskat.Two
