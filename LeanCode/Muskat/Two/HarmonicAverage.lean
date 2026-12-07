module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! A smooth, compactly supported radial test reproducing the value of an
entire harmonic function at the center, at every dilation. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Complex
open scoped Topology ContDiff

namespace Muskat.Two

def radialCutoff : ContDiffBump (0 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩

def meanWeight (z : ℂ) : ℝ := radialCutoff (‖z‖^2)

theorem meanWeight_nonneg (z : ℂ) : 0 ≤ meanWeight z := radialCutoff.nonneg
theorem meanWeight_le_one (z : ℂ) : meanWeight z ≤ 1 := radialCutoff.le_one

theorem meanWeight_smooth : ContDiff ℝ ∞ meanWeight :=
  radialCutoff.contDiff.comp (contDiff_norm_sq ℝ)

theorem meanWeight_off {z : ℂ} (hz : 1 ≤ ‖z‖) : meanWeight z = 0 := by
  apply radialCutoff.zero_of_le_dist
  change (1:ℝ) ≤ dist (‖z‖^2) 0
  rw [dist_zero_right,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  nlinarith

theorem meanWeight_support : tsupport meanWeight ⊆ Metric.closedBall 0 1 := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  by_contra hn
  exact hz (meanWeight_off (show 1 ≤ ‖z‖ by simpa using (le_of_lt (by simpa using hn : 1 < ‖z‖))))

theorem meanWeight_compact : HasCompactSupport meanWeight :=
  (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _) meanWeight_support

theorem meanWeight_mass_pos : 0 < ∫ z, meanWeight z := by
  have h0 : meanWeight 0 = 1 := by
    apply radialCutoff.one_of_mem_closedBall
    change dist (‖(0:ℂ)‖^2) 0 ≤ 1/2
    norm_num
  apply integral_pos_of_integrable_nonneg_nonzero meanWeight_smooth.continuous
    (meanWeight_smooth.continuous.integrable_of_hasCompactSupport meanWeight_compact)
    meanWeight_nonneg
  exact h0.trans_ne one_ne_zero

theorem angular_mean {h : ℂ → ℝ} (hh : HarmonicOnNhd h univ) (r : ℝ) :
    (∫ θ in Ioo (-Real.pi) Real.pi, h (circleMap 0 r θ)) = 2*Real.pi*h 0 := by
  have hc := HarmonicOnNhd.circleAverage_eq (hh.mono (subset_univ (Metric.closedBall 0 |r|)))
  rw [Real.circleAverage_eq_integral_add (-Real.pi)] at hc
  change (2*Real.pi)⁻¹ * (∫ θ in (0:ℝ)..2*Real.pi, h (circleMap 0 r (θ + -Real.pi))) = h 0 at hc
  rw [intervalIntegral.integral_comp_add_right (fun θ => h (circleMap 0 r θ)),zero_add,
    show 2*Real.pi + -Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),integral_Ioc_eq_integral_Ioo] at hc
  exact (inv_mul_eq_iff_eq_mul₀ (by positivity : 2*Real.pi ≠ 0)).mp hc

/-- Smooth radial averaging reproduces the central value, with the same
positive normalization constant for every real positive observation scale. -/
theorem harmonic_weightedMean {h : ℂ → ℝ} (hh : HarmonicOnNhd h univ) (R : ℝ) :
    (∫ z, meanWeight z * h (R • z)) = (∫ z, meanWeight z) * h 0 := by
  let T := Ioo (-Real.pi) Real.pi
  let J := Ioc (0:ℝ) 1
  let V := J ×ˢ T
  have hc : Continuous h := continuous_iff_continuousAt.mpr fun x => (hh x (mem_univ _)).1.continuousAt
  have hi : Integrable (fun z => meanWeight z * h (R • z)) :=
    (meanWeight_smooth.continuous.mul (hc.comp ((continuous_const (y := R)).smul continuous_id))).integrable_of_hasCompactSupport
      meanWeight_compact.mul_right
  have hi' := (meanWeight_smooth.continuous.integrable_of_hasCompactSupport (μ := volume) meanWeight_compact).mul_const (h 0)
  rw [← integral_mul_const,← sub_eq_zero,← integral_sub hi hi']
  let f (z : ℂ) := meanWeight z * h (R • z) - meanWeight z * h 0
  change (∫ z, f z) = 0
  rw [← Complex.integral_comp_polarCoord_symm f]
  let Z (v : ℝ × ℝ) := circleMap 0 v.1 v.2
  have hZ : Continuous Z := by dsimp [Z,circleMap]; fun_prop
  have hpolar (v : ℝ × ℝ) : Complex.polarCoord.symm v = Z v := by simp [Z,circleMap,Complex.exp_mul_I]
  simp only [hpolar]
  let F (v : ℝ × ℝ) := v.1 * f (Z v)
  change (∫ v in Ioi 0 ×ˢ T, F v) = 0
  have hsub : V ⊆ Ioi 0 ×ˢ T := Set.prod_mono_left fun _ hx => hx.1
  have hcut : (∫ v in Ioi 0 ×ˢ T, F v) = ∫ v in V, F v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) hsub
    rintro v ⟨hv,hn⟩
    have hh : 1 < v.1 := lt_of_not_ge (fun hh => hn ⟨⟨hv.1,hh⟩,hv.2⟩)
    have hZ' : 1 ≤ ‖Z v‖ := by simpa [Z,norm_circleMap_zero,abs_of_pos (zero_lt_one.trans hh)] using hh.le
    simp [F, f,meanWeight_off hZ']
  have hFc : Continuous F := by
    have hh' : Continuous f := (meanWeight_smooth.continuous.mul (hc.comp ((continuous_const (y := R)).smul continuous_id))).sub
      (meanWeight_smooth.continuous.mul (continuous_const (y := h 0)))
    exact continuous_fst.mul (hh'.comp hZ)
  have hFI : IntegrableOn F V := (hFc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have hp : volume.restrict V = (volume.restrict J).prod (volume.restrict T) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
  rw [hcut,hp,integral_prod F (hp ▸ hFI)]
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro r hr
  have hz (θ : ℝ) : R • Z (r,θ) = circleMap 0 (R*r) θ := by simp [Z,circleMap,real_smul,mul_assoc]
  have hw (θ : ℝ) : meanWeight (Z (r,θ)) = radialCutoff (r^2) := by simp [meanWeight,Z,norm_circleMap_zero]
  have he (θ : ℝ) : F (r,θ) = (r*radialCutoff (r^2))*(h (circleMap 0 (R*r) θ)-h 0) := by
    dsimp only [F,f,Prod.fst]
    rw [hw,hz]
    ring
  simp_rw [he]
  have hiθ : IntegrableOn (fun θ => h (circleMap 0 (R*r) θ)) T :=
    (((hc.comp (differentiable_circleMap 0 (R*r)).continuous).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self)
  rw [integral_const_mul,integral_sub hiθ (integrableOn_const (by simp [T,Real.volume_Ioo])),angular_mean hh,setIntegral_const]
  have hm : volume.real T = 2*Real.pi := by
    simp [T,measureReal_def,Real.volume_Ioo,Real.pi_pos.le,two_mul]
  simp [hm]

end Muskat.Two
