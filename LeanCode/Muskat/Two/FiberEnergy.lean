module

public import Muskat.Two.WholeRadial
public import Muskat.Two.WeakChain
public import Muskat.Two.FlatTransmission
public import Muskat.Two.CapacityCutoff

@[expose] public section

/-! Composition with smooth radial target tests bounds their source
energies by the Jacobian area identity, and every fiber is a null set. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

theorem fiber_ae {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F) (hJ : LocallyIntegrable J volume)
    (hp : ∀ᵐ z : ℂ, 0 < J z) (whole : WholeRadialLaw F J) (q : ℂ) : ∀ᵐ z : ℂ, F z ≠ q := by
  let K := F ⁻¹' {q}
  let hK := hF.isCompact_preimage (isCompact_singleton (X := ℂ) (x := q))
  let M := ∫ z in K,J z
  have hb (ρ : ℝ) (hρ : 0 < ρ) : M ≤ ρ^2*Real.pi := by
    let h := radialBump ρ
    let f (z : ℂ) := h (‖F z-q‖^2)*J z
    have hi : Integrable f := radialProduct_integrable hF hJ q hρ (radialBump_smooth ρ).continuous (fun _ hs => radialBump_zero hρ hs)
    have hnon : 0 ≤ᵐ[volume] f := hp.mono fun _ hz => mul_nonneg (Real.smoothTransition.nonneg _) hz.le
    have hwhole := whole q ρ hρ h (radialBump_smooth ρ) (radialBump_const hρ) (fun _ hs => radialBump_zero hρ hs)
    have h₁ : M = ∫ z in K,f z := setIntegral_congr_fun hK.measurableSet (fun z hz => by
      change J z = radialBump ρ (‖F z-q‖^2)*J z
      rw [show F z = q from hz,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),radialBump_one hρ (by positivity),one_mul])
    have h₂ := setIntegral_mono_set (s := K) (t := univ) hi.integrableOn (ae_restrict_of_ae hnon) (.of_forall fun z _ => mem_univ (z:ℂ))
    rw [setIntegral_univ] at h₂
    change (∫ z,f z) = ∫ z : ℂ,h (‖z‖^2) at hwhole
    apply (h₁.le.trans (h₂.trans hwhole.le)).trans
    let A := closedBall (0:ℂ) ρ
    have hA := isCompact_closedBall (0:ℂ) ρ
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A) (fun z hz => radialBump_zero hρ
      ((sq_le_sq₀ hρ.le (norm_nonneg _)).mpr (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)).le))]
    have hI : IntegrableOn (fun z : ℂ => h (‖z‖^2)) A := ((radialBump_smooth ρ).continuous.comp
      (continuous_norm.pow 2)).continuousOn.integrableOn_compact hA
    have hle := setIntegral_mono_on hI (integrableOn_const hA.measure_lt_top.ne (C := (1:ℝ)))
      hA.measurableSet (fun z _ => Real.smoothTransition.le_one _)
    simpa [setIntegral_const,A,h,measureReal_def,Complex.volume_closedBall,ENNReal.toReal_ofReal hρ.le] using hle
  have hlim : Tendsto (fun r : ℝ => r^2*Real.pi) (𝓝[>] 0) (𝓝 0) := by
    have H : Continuous (fun r : ℝ => r^2*Real.pi) := (continuous_id.pow 2).mul continuous_const
    simpa only [zero_pow (by decide : (2:ℕ)≠0),zero_mul] using (H.tendsto 0).mono_left nhdsWithin_le_nhds
  have ht := ge_of_tendsto hlim (by filter_upwards [self_mem_nhdsWithin] with r hr using hb r hr)
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_restrict_of_ae (s := K) (hp.mono fun _ hz => hz.le))
    (hJ.integrableOn_isCompact hK)).mp (le_antisymm ht (integral_nonneg_of_ae (ae_restrict_of_ae (s := K) (hp.mono fun _ hz => hz.le))))
  filter_upwards [(ae_restrict_iff' (s := K) hK.measurableSet).mp he,hp] with z hz hpos
  exact fun eq => hpos.ne' (hz eq)

def radialScalar (h : ℝ → ℝ) (q z : ℂ) := h (‖z-q‖^2)

theorem radialScalar_smooth {h : ℝ → ℝ} (ch : ContDiff ℝ ∞ h) (q : ℂ) : ContDiff ℝ ∞ (radialScalar h q) := by
  have H (z : ℂ) : ‖z-q‖^2 = (z.re-q.re)^2+(z.im-q.im)^2 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply,pow_two]
  change ContDiff ℝ ∞ (fun z : ℂ => h (‖z-q‖^2))
  simp_rw [H]
  exact ch.comp (((Complex.reCLM.contDiff.sub contDiff_const).pow 2).add ((Complex.imCLM.contDiff.sub contDiff_const).pow 2))

theorem radialScalar_partials {h : ℝ → ℝ} (ch : ContDiff ℝ ∞ h) (q z : ℂ) :
    (spatialD 1 (radialScalar h q) z)^2+(spatialD Complex.I (radialScalar h q) z)^2 =
      4*‖z-q‖^2*(deriv h (‖z-q‖^2))^2 := by
  let X := Complex.reCLM.hasFDerivAt (x := z) |>.sub_const q.re
  let Y := Complex.imCLM.hasFDerivAt (x := z) |>.sub_const q.im
  have hg (z : ℂ) : ‖z-q‖^2 = (z.re-q.re)^2+(z.im-q.im)^2 := by rw [Complex.sq_norm]; simp [Complex.normSq_apply,pow_two]
  have HD := ((ch.differentiable (by simp) _).hasDerivAt.comp_hasFDerivAt z ((X.mul X).add (Y.mul Y)))
  have eq : radialScalar h q = h ∘ (fun z : ℂ => (z.re-q.re)*(z.re-q.re)+(z.im-q.im)*(z.im-q.im)) := by
    funext w; simp only [radialScalar,hg,pow_two,Function.comp_apply]
  change HasFDerivAt (h ∘ (fun z : ℂ => (z.re-q.re)*(z.re-q.re)+(z.im-q.im)*(z.im-q.im))) _ z at HD
  rw [eq,spatialD,spatialD,HD.fderiv,hg]
  simp only [smul_apply,add_apply,smul_eq_mul,Complex.reCLM_apply,Complex.imCLM_apply,Pi.mul_apply,Pi.add_apply,
    Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,mul_one,mul_zero,zero_add,add_zero,pow_two]
  ring

theorem chainGradient_energy {h : ℂ → ℝ} (F : ℂ → ℂ) (D E : ℂ → ℂ) (z : ℂ) :
    energyDensity (chainGradient h F D E) z ≤ ((spatialD 1 h (F z))^2+(spatialD Complex.I h (F z))^2)*(‖D z‖^2+‖E z‖^2) := by
  let a := spatialD 1 h (F z)
  let b := spatialD Complex.I h (F z)
  have hh := norm_add_le (a • D z) (b • E z)
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs] at hh
  have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh
  rw [energyDensity_norm]; change ‖a • D z+b • E z‖^2 ≤ (a^2+b^2)*(‖D z‖^2+‖E z‖^2)
  nlinarith [sq_nonneg (|a| * ‖E z‖-|b| * ‖D z‖),sq_abs a,sq_abs b,
    congrArg (·*‖D z‖^2) (sq_abs a),congrArg (·*‖E z‖^2) (sq_abs b),congrArg (·*‖E z‖^2) (sq_abs a),congrArg (·*‖D z‖^2) (sq_abs b)]

theorem radialChain_disk_energy {F : ℂ → ℂ} {D E : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F)
    (hu : WeakSpatialGradient (fun z => (F z).re) D) (hv : WeakSpatialGradient (fun z => (F z).im) E)
    (hJ : LocallyIntegrable J volume) (hpos : ∀ᵐ z : ℂ, 0 ≤ J z) {B : ℝ} (hB : 0 ≤ B)
    (distort : ∀ᵐ z : ℂ, ‖D z‖^2+‖E z‖^2 ≤ B*J z) (whole : WholeRadialLaw F J)
    (q : ℂ) (h : ℝ → ℝ) (ch : ContDiff ℝ ∞ h) (ρ : ℝ) (hρ : 0 < ρ)
    (h0 : (fun s => 4*s*(deriv h s)^2) =ᶠ[𝓝 0] fun _ => 0)
    (hoff : ∀ s ≥ ρ^2, 4*s*(deriv h s)^2=0) (x : ℂ) (R : ℝ) :
    diskEnergy (chainGradient (radialScalar h q) F D E) x R ≤ B*∫ z : ℂ,4*‖z‖^2*(deriv h (‖z‖^2))^2 := by
  let A (s : ℝ) := 4*s*(deriv h s)^2
  have cA : ContDiff ℝ ∞ A := (contDiff_const.mul contDiff_id).mul ((contDiff_infty_iff_deriv.mp ch).2.pow 2)
  have hzero : A 0 = 0 := by simp [A]
  have H := whole q ρ hρ A cA (by simpa only [hzero] using h0) hoff
  let G := chainGradient (radialScalar h q) F D E
  let k (z : ℂ) := A (‖F z-q‖^2)*J z
  have hi : Integrable k := radialProduct_integrable hF hJ q hρ cA.continuous hoff
  have non : 0 ≤ᵐ[volume] k := hpos.mono fun z hz => mul_nonneg (by dsimp only [A]; positivity) hz
  have hc := weakChain hF.continuous hu hv ((radialScalar_smooth ch q).of_le (m := 1) (by decide))
  let K := closedBall x R
  let hK := isCompact_closedBall x R
  have hh (z) := chainGradient_energy (h := radialScalar h q) F D E z
  have hle : diskEnergy G x R ≤ B*∫ z in K,k z := by
    unfold diskEnergy; rw [← integral_const_mul]
    apply integral_mono_ae (local_energy_integrable (hc.1 K hK).2) (hi.integrableOn.const_mul B)
    filter_upwards [ae_restrict_of_ae (s := K) distort] with z hz
    have h := hh z
    rw [radialScalar_partials ch] at h
    exact h.trans ((mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq (by dsimp only [k,A]; ring))
  have hk := setIntegral_mono_set (s := K) (t := univ) hi.integrableOn (ae_restrict_of_ae non) (.of_forall fun z _ => mem_univ (z:ℂ))
  rw [setIntegral_univ] at hk
  exact hle.trans (mul_le_mul_of_nonneg_left (hk.trans H.le) hB)

end Muskat.Two
