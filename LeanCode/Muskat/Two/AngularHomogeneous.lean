module

public import Muskat.Two.AngularWedge

@[expose] public section

/-! # Global homogeneous cone modes in the fixed physical coordinate system -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology

namespace Muskat.Two

local instance : Fact (0 < 2*π) := ⟨Real.two_pi_pos⟩
local instance : CompactSpace Real.Angle := (inferInstance : CompactSpace (AddCircle (2*π)))

theorem unitPhase_arg_angle (θ : ℝ) : ((unitPhase θ).arg : Real.Angle) = (θ:Real.Angle) := by
  rw [unitPhase,Complex.arg_exp_mul_I,Real.Angle.coe_toIocMod]

theorem unitPhase_eq_of_angle {θ φ : ℝ} (h : (θ:Real.Angle)=(φ:Real.Angle)) : unitPhase θ=unitPhase φ := by
  apply Complex.ext
  · simpa only [unitPhase_re,Real.Angle.cos_coe] using congrArg Real.Angle.cos h
  · simpa only [unitPhase_im,Real.Angle.sin_coe] using congrArg Real.Angle.sin h

namespace AngularCone.Transfer
variable {C : AngularCone} {k : ℝ}

/-- The periodic transfer is a single continuous function of the angle
modulo a full turn. -/
def angularValue (Q : C.Transfer k) : C(Real.Angle,ℂ) :=
  ⟨AddCircle.liftIco (2*π) (-C.lowerAngle) Q.value,AddCircle.liftIco_continuous (p:=2*π) (a:=-C.lowerAngle)
    (by simpa [sub_eq_add_neg,add_comm] using Q.value_periodic) Q.value_continuous.continuousOn⟩

theorem angularValue_eq (Q : C.Transfer k) {θ : ℝ} (hθ : θ ∈ Icc (-C.lowerAngle) (2*π-C.lowerAngle)) :
    Q.angularValue (θ:Real.Angle)=Q.value θ := by
  have H : -C.lowerAngle+2*π=2*π-C.lowerAngle := by ring
  change AddCircle.liftIco (2*π) (-C.lowerAngle) Q.value (θ : AddCircle (2*π))=Q.value θ
  rcases hθ.2.eq_or_lt with he|hl
  · rw [he,← H,AddCircle.coe_add_period,AddCircle.liftIco_coe_apply (left_mem_Ico.mpr (by linarith [Real.pi_pos])),H,Q.value_periodic]
  · apply AddCircle.liftIco_coe_apply;rw [H];exact ⟨hθ.1,hl⟩

/-- Homogeneous mode relative to a physical bisector at angle β. -/
def homogeneous (Q : C.Transfer k) (β : ℝ) (z : ℂ) : ℂ :=
  ‖z‖^k • Q.angularValue ((z.arg:Real.Angle)-(β:Real.Angle))

theorem homogeneous_zero (Q : C.Transfer k) (hk : 0 < k) (β : ℝ) : Q.homogeneous β 0=0 := by
  simp [homogeneous,Real.zero_rpow hk.ne']

theorem homogeneous_scale (Q : C.Transfer k) (β : ℝ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    Q.homogeneous β (r • z)=r^k • Q.homogeneous β z := by
  rw [homogeneous,homogeneous,norm_smul,Real.norm_eq_abs,abs_of_pos hr,Real.mul_rpow hr.le (norm_nonneg _),mul_smul]
  rw [show (r • z).arg=z.arg by change ((r:ℂ)*z).arg=z.arg;exact Complex.arg_real_mul z hr]

theorem homogeneous_continuous (Q : C.Transfer k) (hk : 0 < k) (β : ℝ) : Continuous (Q.homogeneous β) := by
  apply continuous_iff_continuousAt.mpr;intro z
  have hn : Continuous (fun z : ℂ => ‖z‖^k) :=
    continuous_norm.rpow_const (fun _ => Or.inr hk.le)
  by_cases hz : z=0
  · subst z;rw [ContinuousAt,Q.homogeneous_zero hk,tendsto_zero_iff_norm_tendsto_zero]
    have H := (hn.continuousAt (x:=(0:ℂ))).tendsto.mul_const ‖Q.angularValue‖
    simp only [norm_zero,Real.zero_rpow hk.ne',zero_mul] at H
    apply squeeze_zero (fun _ => norm_nonneg _) _ H
    intro w
    change ‖‖w‖ ^ k • Q.angularValue _‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    exact mul_le_mul_of_nonneg_left (Q.angularValue.norm_coe_le_norm _) (Real.rpow_nonneg (norm_nonneg _) _)
  · exact hn.continuousAt.smul (Q.angularValue.continuous.continuousAt.comp
      ((Complex.continuousAt_arg_coe_angle hz).sub continuousAt_const))

theorem homogeneous_polar (Q : C.Transfer k) (β : ℝ) {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Icc (-C.lowerAngle) (2*π-C.lowerAngle)) :
    Q.homogeneous β (unitPhase β*(r • unitPhase θ))=r^k • Q.value θ := by
  rw [rotate_polar,homogeneous,norm_smul,unitPhase_norm,mul_one,Real.norm_eq_abs,abs_of_pos hr,
    show (r • unitPhase (β+θ)).arg=(unitPhase (β+θ)).arg by exact Complex.arg_real_mul _ hr,unitPhase_arg_angle,Real.Angle.coe_add,add_sub_cancel_left,
    Q.angularValue_eq hθ]

end AngularCone.Transfer

theorem exists_cone_polar (β α : ℝ) {z : ℂ} (hz : z ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ θ ∈ Icc (-α) (2*π-α), z=unitPhase β*(r • unitPhase θ) := by
  let θ := toIcoMod Real.two_pi_pos (-α) (z.arg-β)
  have he : (θ:Real.Angle)=((z.arg-β:ℝ):Real.Angle) := Real.Angle.coe_toIcoMod .. 
  have hθ : θ ∈ Ico (-α) (2*π-α) := by simpa [θ,sub_eq_add_neg,add_comm] using (toIcoMod_mem_Ico Real.two_pi_pos (-α) (z.arg-β))
  refine ⟨‖z‖,norm_pos_iff.mpr hz,θ,⟨hθ.1,hθ.2.le⟩,?_⟩
  rw [rotate_polar,unitPhase_eq_of_angle (θ:=β+θ) (φ:=z.arg) (by rw [Real.Angle.coe_add,he,Real.Angle.coe_sub];abel)]
  exact (Complex.norm_mul_exp_arg_mul_I z).symm

end Muskat.Two
