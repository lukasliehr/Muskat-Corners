module

public import Muskat.Analysis.RadialDegree

@[expose] public section

/-! # The two crossing continua in the weak quasisymmetry estimate -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Two

/-- The preimage of a straight segment from the center meets every
intermediate source circle. The preimage of the ray directed outward
from F(y) gives the second crossing. -/
theorem round_distortion_hits (F : ℂ ≃ₜ ℂ) {y z : ℂ} (hy : ‖y‖ ≤ 1) (hz : ‖z‖ = 1)
    (hfar : 0 < dist (F y) (F 0)) :
    (∀ r ∈ Icc (1/2:ℝ) 1, ∃ w ∈ sphere (0:ℂ) r, dist (F w) (F 0) ≤ dist (F z) (F 0)) ∧
    (∀ r ∈ Icc (1/2:ℝ) 1, ∃ w ∈ sphere y r, dist (F y) (F 0) ≤ dist (F w) (F 0)) := by
  constructor
  · intro r hr
    let P (t : ℝ) := F.symm (F 0+t • (F z-F 0))
    have cP : Continuous P := F.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
    have p₀ : P 0 = 0 := by simp [P]
    have p₁ : P 1 = z := by simp [P]
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc zero_le_one cP.norm.continuousOn (show r ∈ Icc ‖P 0‖ ‖P 1‖ from by
      rw [p₀,p₁,norm_zero,hz]; exact ⟨by linarith [hr.1],hr.2⟩)
    refine ⟨P t,mem_sphere_zero_iff_norm.mpr he,?_⟩
    rw [show F (P t)=F 0+t • (F z-F 0) from F.apply_symm_apply _,dist_eq_norm,add_sub_cancel_left,
      norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1,dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  · let Q (t : ℝ) := F.symm (F 0+(1+t) • (F y-F 0))
    have cQ : Continuous Q := F.symm.continuous.comp (continuous_const.add ((continuous_const.add continuous_id).smul continuous_const))
    have q₀ : Q 0=y := by simp [Q]
    obtain ⟨M,hM⟩ := (isCompact_closedBall y 1).exists_bound_of_continuousOn (f := fun z : ℂ => F z-F 0) (F.continuous.sub continuous_const).continuousOn
    let D := dist (F y) (F 0)
    have hD : 0 < D := hfar
    have hMy : D ≤ M := by simpa [D,dist_eq_norm] using hM y (mem_closedBall_self zero_le_one)
    let T := M/D+1
    have hT : 0 ≤ T := add_nonneg (div_nonneg (hD.le.trans hMy) hD.le) zero_le_one
    have he (t : ℝ) (ht : 0 ≤ t) : dist (F (Q t)) (F 0) = (1+t)*D := by
      rw [show F (Q t) = F 0+(1+t) • (F y-F 0) from F.apply_symm_apply _,dist_eq_norm,
        add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ 1+t)]
      rw [show D=‖F y-F 0‖ from dist_eq_norm ..]
    have hout : 1 < dist (Q T) y := by
      by_contra! h
      have hh := hM (Q T) (mem_closedBall.mpr h)
      rw [← dist_eq_norm] at hh
      rw [he T hT] at hh
      dsimp only [T] at hh
      rw [add_mul,add_mul,div_mul_cancel₀ _ hD.ne'] at hh
      linarith
    intro r hr
    obtain ⟨t,ht,ht'⟩ := intermediate_value_Icc hT (cQ.dist continuous_const).continuousOn
      (show r ∈ Icc (dist (Q 0) y) (dist (Q T) y) from by
        rw [q₀,dist_self]; exact ⟨by linarith [hr.1],hr.2.trans hout.le⟩)
    refine ⟨Q t,mem_sphere.mpr ht',?_⟩
    rw [he t ht.1]
    change D ≤ (1+t)*D
    nlinarith [mul_nonneg ht.1 hD.le]

end Muskat.Two
