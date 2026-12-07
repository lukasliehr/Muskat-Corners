module

public import Mathlib

@[expose] public section

/-! # Integrals over a plane disk in radius and angle -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory Metric Real
open scoped Topology ContDiff
namespace Muskat.Proof

theorem integral_closedDisk_polar (c : ℂ) {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in closedBall c R, f z) = ∫ r in (0:ℝ)..R, ∫ θ in (-π)..π, r*f (circleMap c r θ) := by
  let T := Ioo (-π) π
  let V := Ioc (0:ℝ) R ×ˢ T
  let B := closedBall c R
  let k := B.indicator f
  let g (z : ℂ) := k (c+z)
  let F (z : ℝ × ℝ) := z.1*f (circleMap c z.1 z.2)
  have he (z : ℝ × ℝ) : c+Complex.polarCoord.symm z = circleMap c z.1 z.2 := by
    simp [circleMap,Complex.exp_mul_I]
  have hrad {z : ℝ × ℝ} (hz : 0 < z.1) : circleMap c z.1 z.2 ∈ B ↔ z.1 ≤ R := by
    simp [B,mem_closedBall,dist_eq_norm,circleMap,abs_of_pos hz]
  have hT : MeasurableSet T := measurableSet_Ioo
  have hV : MeasurableSet V := measurableSet_Ioc.prod hT
  have hpol : ∀ᵐ z ∂volume.restrict (Ioi (0:ℝ) ×ˢ T), z.1 • g (Complex.polarCoord.symm z) = V.indicator F z := by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure (ℝ × ℝ))) (measurableSet_Ioi.prod hT)] with z hz
    dsimp only [g,k]
    rw [he]
    by_cases h : z.1 ≤ R
    · have h' : z ∈ V := ⟨⟨hz.1,h⟩,hz.2⟩
      simp only [indicator_of_mem ((hrad hz.1).mpr h),indicator_of_mem h',F,smul_eq_mul]
    · have h' : z ∉ V := fun hh => h hh.1.2
      simp only [indicator_of_notMem (mt (hrad hz.1).mp h),indicator_of_notMem h',smul_zero]
  have cF : Continuous F := by dsimp [F,circleMap]; fun_prop
  have hi : IntegrableOn F V := (cF.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  have setμ : (volume : Measure (ℝ × ℝ)).restrict V = (volume.restrict (Ioc 0 R)).prod (volume.restrict T) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  change (∫ z, k z) = _
  rw [← integral_add_left_eq_self k c,← Complex.integral_comp_polarCoord_symm g]
  change (∫ z in Ioi (0:ℝ) ×ˢ T, z.1 • g (Complex.polarCoord.symm z)) = _
  rw [integral_congr_ae hpol,integral_indicator hV,Measure.restrict_restrict hV,
    inter_eq_left.mpr (Set.prod_mono Ioc_subset_Ioi_self Subset.rfl),setμ,integral_prod F (setμ ▸ hi)]
  rw [intervalIntegral.integral_of_le hR]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro r hr
  change (∫ θ in T, F (r,θ)) = ∫ θ in (-π)..π, r*f (circleMap c r θ)
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π),← Measure.restrict_congr_set Ioo_ae_eq_Ioc]

end Muskat.Proof
