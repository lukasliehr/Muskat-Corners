module

public import Muskat.Two.AngularCoordinate
public import Muskat.Analysis.RadialDegree

@[expose] public section

/-! # Independence of the chosen starting ray in a physical boundary winding -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two

def startLoop (F : ℂ → ℂ) (cF : Continuous F) (R a : ℝ) : C(I,ℂ) :=
  ⟨fun t => F (R • unitPhase (2*π*(t:ℝ)+a)),cF.comp ((unitPhase_continuous.comp
    ((continuous_const.mul continuous_subtype_val).add continuous_const)).const_smul R)⟩

theorem startLoop_continuous {F : ℂ → ℂ} (hF : Continuous F) (R : ℝ) :
    Continuous (startLoop F hF R) := by
  let G : C(ℝ × I,ℂ) := ⟨fun p => F (R • unitPhase (2*π*(p.2:ℝ)+p.1)),hF.comp ((unitPhase_continuous.comp
    ((continuous_const.mul (continuous_subtype_val.comp continuous_snd)).add continuous_fst)).const_smul R)⟩
  exact G.curry.continuous

theorem startLoop_closed {F : ℂ → ℂ} (hF : Continuous F) (R a : ℝ) :
    startLoop F hF R a 0=startLoop F hF R a 1 := by
  change F (R • unitPhase (2*π*0+a))=F (R • unitPhase (2*π*1+a))
  rw [mul_zero,zero_add,mul_one,add_comm,AngularCone.unitPhase_period]

/-- Moving the initial point of a counterclockwise circle leaves the curve's
winding about zero unchanged. -/
theorem winding_rebase_circle {F : ℂ → ℂ} (hF : Continuous F) {R : ℝ} (hR : 0 < R)
    (hne : ∀ z ≠ 0, F z ≠ 0) (a : ℝ) :
    windingNumber (startLoop F hF R a) 0 = windingNumber (diskBoundaryCurve F hF 0 R) 0 := by
  let L := startLoop F hF R
  have H (s : ℝ) (t : I) : L s t ≠ 0 := hne _ (smul_ne_zero hR.ne' (Complex.exp_ne_zero _))
  have hlc : IsLocallyConstant (fun s => windingNumber (L s) 0) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro s
    obtain ⟨x,_,hx⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ:Set I).Nonempty) (L s).continuous.norm.continuousOn
    have hh := (startLoop_continuous hF R).continuousAt.tendsto (x:=s)
    filter_upwards [hh.eventually (ball_mem_nhds _ (norm_pos_iff.mpr (H s x)))] with y hy
    symm
    apply windingNumber_eq_of_dist_lt (startLoop_closed ..) (startLoop_closed ..)
    intro t;rw [sub_zero]
    exact (((L y-L s).norm_coe_le_norm t).trans_lt (mem_ball_iff_norm.mp hy)).trans_le (hx (mem_univ t))
  have hh : L (-π) = diskBoundaryCurve F hF 0 R := by
    ext x; change F (R • unitPhase (2*π*(x:ℝ)+ -π))=F (circleMap 0 R (2*π*(x:ℝ)-π))
    rw [circleMap_zero,Complex.real_smul];rfl
  rw [← hh]
  exact hlc.apply_eq_of_preconnectedSpace a (-π)

theorem rotated_circle_winding (C : AngularCone) {F : ℂ → ℂ} (hF : Continuous F) {R : ℝ} (hR : 0 < R)
    (hne : ∀ z ≠ 0, F z ≠ 0) (β : ℝ) :
    windingNumber (C.circleLoop (fun z => F (unitPhase β*z)) (hF.comp (continuous_const.mul continuous_id)) R) 0 =
      windingNumber (diskBoundaryCurve F hF 0 R) 0 := by
  rw [← winding_rebase_circle hF hR hne (β-C.lowerAngle)]
  congr 1;ext x
  change F (unitPhase β*(R • unitPhase (C.theta x))) = F (R • unitPhase (2*π*(x:ℝ)+(β-C.lowerAngle)))
  rw [mul_smul_comm,← unitPhase_add]
  congr 3;unfold AngularCone.theta;ring

end Muskat.Two
