module

public import Muskat.Two.AngularHomogeneous
public import Muskat.Two.AngularCircle
public import Muskat.Two.ModePair

@[expose] public section

/-! # The two fixed physical modes of a downward graph wedge

The stream on the right graph ray at horizontal distance one is normalized to
one in each mode. This fixes both orientations independently of any solution.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two
namespace AngularCone
variable (C : AngularCone)

def physical (odd : Bool) (β : ℝ) : ℂ → ℂ := (C.canonical odd 1).homogeneous β

theorem physical_continuous (odd : Bool) (β : ℝ) : Continuous (C.physical odd β) :=
  (C.canonical odd 1).homogeneous_continuous (C.degree_pos ..) _

/-- Normalize the physical stream at a chosen point of the right ray. -/
def oriented (odd : Bool) (β : ℝ) (v z : ℂ) : ℂ :=
  (C.physical odd β v).re⁻¹ • C.physical odd β z

theorem oriented_continuous (odd : Bool) (β : ℝ) (v : ℂ) : Continuous (C.oriented odd β v) :=
  (C.physical_continuous odd β).const_smul ((C.physical odd β v).re⁻¹)

theorem oriented_scale (odd : Bool) (β : ℝ) (v z : ℂ) {r : ℝ} (hr : 0 < r) :
    C.oriented odd β v (r • z)=r^(C.degree odd 1) • C.oriented odd β v z := by
  simp only [oriented,physical,Transfer.homogeneous_scale _ _ hr,smul_smul];rw [mul_comm _ (r^(C.degree odd 1))]

theorem oriented_value (odd : Bool) (β : ℝ) (v : ℂ) (hv : (C.physical odd β v).re ≠ 0) :
    (C.oriented odd β v v).re=1 := by rw [oriented,Complex.smul_re,smul_eq_mul,inv_mul_cancel₀ hv]

end AngularCone

section WedgePair

variable {p q l h : ℝ} (hpq : q < p) (hl : 0 < l) (hh : 0 < h) (hμ : l ≠ h)

abbrev vertexRay (q : ℝ) : ℂ := ⟨1,q⟩

theorem wedge_physical_ray_ne (odd : Bool) :
    ((graphCone hpq hl hh).physical odd (bisector p q) (vertexRay q)).re ≠ 0 := by
  let C := graphCone hpq hl hh
  rw [show vertexRay q= _ from rightSlopePoint p q]
  change ((C.canonical odd 1).homogeneous _ (unitPhase _*(_ • unitPhase C.lowerAngle))).re ≠ 0
  rw [AngularCone.Transfer.homogeneous_polar _ _ (inv_pos.mpr (Real.cos_arctan_pos q))
    (show C.lowerAngle ∈ Icc (-C.lowerAngle) (2*π-C.lowerAngle) from ⟨by linarith [C.angle_pos],by linarith [C.angle_lt,Real.pi_pos]⟩),
    Complex.smul_re,smul_eq_mul]
  exact mul_ne_zero (Real.rpow_pos_of_pos (inv_pos.mpr (Real.cos_arctan_pos q)) _).ne' (C.canonical_ray odd)

def lowParity (l h : ℝ) : Bool := decide (l<h)

theorem ordered_degrees (hμ : l ≠ h) :
    let C := graphCone hpq hl hh
    C.degree (lowParity l h) 1 < 1 ∧ 1 < C.degree (!(lowParity l h)) 1 := by
  let C := graphCone hpq hl hh
  change C.degree (lowParity l h) 1 < 1 ∧ 1 < C.degree (!(lowParity l h)) 1
  rcases lt_or_gt_of_ne hμ with hlt|hlt
  · simpa [lowParity,hlt] using C.first_interlacing.2 hlt
  · simpa [lowParity,hlt.not_gt] using C.first_interlacing.1 hlt

/-- A fixed pair of homogeneous fields for a wedge with given slopes and
viscosities. Both right-ray stream values equal one. -/
def wedgeModePair (hpq : q < p) (hl : 0 < l) (hh : 0 < h) (hμ : l ≠ h) : CornerModePair (⟨1,q⟩:ℂ) := by
  let C := graphCone hpq hl hh
  let odd := lowParity l h
  let β := bisector p q
  let v := vertexRay q
  have H := ordered_degrees hpq hl hh hμ
  exact
    {lowDegree := C.degree odd 1
     highDegree := C.degree (!odd) 1
     low_pos := C.degree_pos ..
     low_lt_one := H.1
     one_lt_high := H.2
     high_lt_two := by have H := (C.degree_bounds (!odd) 1).2;norm_num at H;linarith
     low := C.oriented odd β v
     high := C.oriented (!odd) β v
     low_cont := C.oriented_continuous ..
     high_cont := C.oriented_continuous ..
     low_scale := fun _ hr z => C.oriented_scale _ _ _ z hr
     high_scale := fun _ hr z => C.oriented_scale _ _ _ z hr
     low_ray := (C.oriented_value _ _ _ (wedge_physical_ray_ne hpq hl hh odd)).trans_ne one_ne_zero
     high_ray := (C.oriented_value _ _ _ (wedge_physical_ray_ne hpq hl hh (!odd))).trans_ne one_ne_zero}

theorem wedgeModePair_right_values :
    let P := wedgeModePair hpq hl hh hμ
    (P.low (⟨1,q⟩:ℂ)).re=1 ∧ (P.high (⟨1,q⟩:ℂ)).re=1 :=
  ⟨(graphCone hpq hl hh).oriented_value _ _ _ (wedge_physical_ray_ne hpq hl hh (lowParity l h)),
    (graphCone hpq hl hh).oriented_value _ _ _ (wedge_physical_ray_ne hpq hl hh (!(lowParity l h)))⟩

theorem global_power_of_outer {F : ℂ → ℂ} (hF : Continuous F)
    (hg : ∃ A N : ℝ, ∀ z, 1 ≤ ‖z‖ → ‖F z‖ ≤ A*‖z‖^N) :
    ∃ G P : ℝ, 0 ≤ P ∧ ∀ z, ‖F z‖ ≤ G*(1+‖z‖^P) := by
  obtain ⟨A,N,hA⟩ := hg
  obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn hF.continuousOn
  let G := max |A| (max B 0)
  have gpos : 0 ≤ G := (abs_nonneg A).trans (le_max_left ..)
  refine ⟨G,max N 0,le_max_right ..,fun z => ?_⟩
  have powpos := Real.rpow_nonneg (norm_nonneg z) (max N 0)
  by_cases hz : 1 ≤ ‖z‖
  · apply (hA z hz).trans
    have H := mul_le_mul ((le_abs_self A).trans (le_max_left ..)) (Real.rpow_le_rpow_of_exponent_le hz (le_max_left N 0))
      (Real.rpow_nonneg (norm_nonneg z) N) gpos
    linarith only [H,gpos]
  · have H := hB z (mem_closedBall_zero_iff.mpr (le_of_not_ge hz))
    exact H.trans (((le_max_left B 0).trans (le_max_right ..)).trans (by nlinarith only [mul_nonneg gpos powpos]))

/-- Classification of a hydraulic blowup on the actual graph wedge. The weak
gradient data are taken in physical coordinates, with the original slope and
viscosity order. The winding is the standard disk boundary winding. -/
theorem wedge_two_mode_coordinate {u v : ℂ → ℝ} {D : ℂ → ℂ} (cu : Continuous u) (cv : Continuous v)
    (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v (conjugateGradient (phaseValue (wedge p q) l h) D))
    (h₀ : (⟨u 0,v 0⟩:ℂ)=0) (hn : ∀ z ≠ 0, (⟨u z,v z⟩:ℂ) ≠ 0)
    (hg : ∃ A N : ℝ, ∀ z : ℂ, 1 ≤ ‖z‖ → ‖(⟨u z,v z⟩:ℂ)‖ ≤ A*‖z‖^N)
    (hw : ∀ r : ℝ, 0 < r → windingNumber (diskBoundaryCurve (fun z => (⟨u z,v z⟩:ℂ))
      (Complex.equivRealProdCLM.symm.continuous.comp (cu.prodMk cv)) 0 r) 0 = 1) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (fun z => (⟨u z,v z⟩:ℂ))=(wedgeModePair hpq hl hh hμ).mix a b := by
  let C := graphCone hpq hl hh
  let β := bisector p q
  let W (z : ℂ) := (⟨u z,v z⟩:ℂ)
  have cW : Continuous W := Complex.equivRealProdCLM.symm.continuous.comp (cu.prodMk cv)
  let F (z : ℂ) := W (unitPhase β*z)
  have cF : Continuous F := cW.comp (continuous_const.mul continuous_id)
  obtain ⟨G,P,hP,hG⟩ := global_power_of_outer cW hg
  have G' (z : ℂ) : ‖F z‖ ≤ G*(1+‖z‖^P) := by simpa [F,norm_mul,unitPhase_norm] using hG (unitPhase β*z)
  have H := graph_sector_analytic hpq hl hh cu cv hu hv
  obtain ⟨a,b,he⟩ := C.two_mode_coordinate cF (by simpa [F] using h₀) hμ H.1 H.2 hP G'
    (fun r hr => (rotated_circle_winding C cW hr hn β).trans (hw r hr))
  let v₀ := vertexRay q
  let s (o : Bool) := (C.physical o β v₀).re
  have hs (o : Bool) : s o ≠ 0 := wedge_physical_ray_ne hpq hl hh o
  have hW (z : ℂ) :
      W z=(a*s false) • C.oriented false β v₀ z + (b*s true) • C.oriented true β v₀ z := by
    have corr (o : Bool) (r : ℝ) :
        (r*s o) • C.oriented o β v₀ z = r • C.physical o β z := by
      change (r*s o) • ((s o)⁻¹ • C.physical o β z)=_
      rw [smul_smul,mul_assoc,mul_inv_cancel₀ (hs o),mul_one]
    rw [corr,corr]
    rcases eq_or_ne z 0 with rfl|hz
    · simp [W,h₀,AngularCone.physical,AngularCone.Transfer.homogeneous_zero _ (C.degree_pos ..)]
    · obtain ⟨r,hr,θ,hθ,rfl⟩ := exists_cone_polar β C.lowerAngle hz
      have hh := he hr θ hθ
      change W (unitPhase β*(r • unitPhase θ))=_ at hh
      rw [hh]
      simp only [AngularCone.physical,AngularCone.Transfer.homogeneous_polar _ _ hr hθ,smul_smul]
      rw [mul_comm a,mul_comm b]
  let o := lowParity l h
  let c (odd : Bool) := if odd then b*s true else a*s false
  have hm : W=(wedgeModePair hpq hl hh hμ).mix (c o) (c (!o)) := by
    funext z;change W z=c o • C.oriented o β v₀ z + c (!o) • C.oriented (!o) β v₀ z
    cases o <;> simpa [c,add_comm] using hW z
  refine ⟨c o,c (!o),?_,hm⟩
  by_contra! h
  have hh := congrFun hm 1
  simp [CornerModePair.mix,h.1,h.2] at hh
  exact hn 1 one_ne_zero hh

end WedgePair
end Muskat.Two
