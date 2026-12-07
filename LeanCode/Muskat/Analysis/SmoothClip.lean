module

public import Mathlib

@[expose] public section

/-! # A smooth contraction whose fixed set is a closed interval -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Real
open scoped ContDiff
namespace Muskat.Proof

def transitionPrimitive (x : ℝ) := ∫ t in 0..x, smoothTransition t

theorem transitionPrimitive_deriv (x : ℝ) :
    HasDerivAt transitionPrimitive (smoothTransition x) x :=
  (smoothTransition.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt

theorem transitionPrimitive_smooth : ContDiff ℝ ∞ transitionPrimitive := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun x => (transitionPrimitive_deriv x).differentiableAt,?_⟩
  rw [show deriv transitionPrimitive = smoothTransition from funext fun x => (transitionPrimitive_deriv x).deriv]
  exact smoothTransition.contDiff

theorem transitionPrimitive_zero {x : ℝ} (hx : x ≤ 0) : transitionPrimitive x = 0 := by
  unfold transitionPrimitive
  rw [intervalIntegral.integral_symm]
  have H : (∫ t in x..0, smoothTransition t) = ∫ _ in x..0, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hx]
    exact fun _ ht => smoothTransition.zero_of_nonpos ht.2
  simp [H]

theorem transitionPrimitive_pos {x : ℝ} (hx : 0 < x) : 0 < transitionPrimitive x :=
  intervalIntegral.integral_pos hx smoothTransition.continuous.continuousOn
    (fun t _ => smoothTransition.nonneg t) ⟨x,⟨hx.le,le_rfl⟩,smoothTransition.pos_of_pos hx⟩

theorem transitionPrimitive_nonneg (x : ℝ) : 0 ≤ transitionPrimitive x := by
  rcases le_or_gt x 0 with hx | hx
  · rw [transitionPrimitive_zero hx]
  · exact (transitionPrimitive_pos hx).le

theorem transitionPrimitive_lipschitz : LipschitzWith 1 transitionPrimitive := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (transitionPrimitive_deriv x).differentiableAt)
  intro x
  change ‖deriv transitionPrimitive x‖ ≤ (1 : ℝ)
  rw [(transitionPrimitive_deriv x).deriv,Real.norm_eq_abs,abs_of_nonneg (smoothTransition.nonneg x)]
  exact smoothTransition.le_one x

def smoothClip (s x : ℝ) := x-transitionPrimitive (x-s)+transitionPrimitive (-x)

theorem smoothClip_contDiff (s : ℝ) : ContDiff ℝ ∞ (smoothClip s) :=
  (contDiff_id.sub (transitionPrimitive_smooth.comp (contDiff_id.sub contDiff_const))).add
    (transitionPrimitive_smooth.comp contDiff_id.neg)

theorem smoothClip_fixed {s : ℝ} (hs : 0 ≤ s) (x : ℝ) : smoothClip s x = x ↔ x ∈ Icc 0 s := by
  unfold smoothClip
  constructor
  · intro h
    constructor
    · by_contra! hneg
      rw [transitionPrimitive_zero (by linarith : x-s ≤ 0)] at h
      linarith [transitionPrimitive_pos (neg_pos.mpr hneg)]
    · by_contra! hgt
      rw [transitionPrimitive_zero (by linarith : -x ≤ 0)] at h
      linarith [transitionPrimitive_pos (sub_pos.mpr hgt)]
  · rintro ⟨hx,hy⟩
    rw [transitionPrimitive_zero (sub_nonpos.mpr hy),transitionPrimitive_zero (neg_nonpos.mpr hx)]
    ring

theorem smoothClip_deriv (s x : ℝ) : HasDerivAt (smoothClip s)
    (1-smoothTransition (x-s)-smoothTransition (-x)) x := by
  have H := ((hasDerivAt_id x).sub ((transitionPrimitive_deriv (x-s)).comp x ((hasDerivAt_id x).sub_const s))).add
    ((transitionPrimitive_deriv (-x)).comp x (hasDerivAt_id x).neg)
  change HasDerivAt (fun z : ℝ => z-transitionPrimitive (z-s)+transitionPrimitive (-z)) _ x
  convert H using 1 <;> first | rfl | ring

theorem smoothClip_deriv_bounds {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    0 ≤ deriv (smoothClip s) x ∧ deriv (smoothClip s) x ≤ 1 := by
  rw [(smoothClip_deriv s x).deriv]
  constructor
  · rcases le_total x 0 with hx | hx
    · rw [smoothTransition.zero_of_nonpos (by linarith : x-s ≤ 0)]
      linarith [smoothTransition.le_one (-x)]
    · rw [smoothTransition.zero_of_nonpos (by linarith : -x ≤ 0)]
      linarith [smoothTransition.le_one (x-s)]
  · linarith [smoothTransition.nonneg (x-s),smoothTransition.nonneg (-x)]

theorem smoothClip_lipschitz {s : ℝ} (hs : 0 ≤ s) : LipschitzWith 1 (smoothClip s) := by
  apply lipschitzWith_of_nnnorm_deriv_le (fun x => (smoothClip_deriv s x).differentiableAt)
  intro x
  change ‖deriv (smoothClip s) x‖ ≤ (1 : ℝ)
  rw [Real.norm_eq_abs,abs_of_nonneg (smoothClip_deriv_bounds hs x).1]
  exact (smoothClip_deriv_bounds hs x).2

theorem smoothClip_posPart_le {s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    max (smoothClip s x) 0 ≤ max x 0 := by
  have h0 := (smoothClip_fixed hs 0).mpr ⟨le_rfl,hs⟩
  rcases le_total x 0 with hx | hx
  · have hm := monotone_of_deriv_nonneg (fun z => (smoothClip_deriv s z).differentiableAt)
      (fun z => (smoothClip_deriv_bounds hs z).1)
    rw [max_eq_right hx,max_eq_right (by simpa only [h0] using hm hx)]
  · have H := (smoothClip_lipschitz hs).dist_le_mul x 0
    simp only [Real.dist_eq,h0,sub_zero,NNReal.coe_one,one_mul,abs_of_nonneg hx] at H
    exact max_le_max ((le_abs_self _).trans H) le_rfl

end Muskat.Proof
