module

public import Muskat.Two.AngularWinding

@[expose] public section

/-! # Parity resolution of the periodic cone transfer space -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology

namespace Muskat.Two
open AngularRadial

@[simp] theorem unitPhase_zero : unitPhase 0=1 := by simp [unitPhase]
@[simp] theorem unitPhase_pi_div_two : unitPhase (π/2)=Complex.I := by
  simp [unitPhase,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]

namespace AngularCone
variable (C : AngularCone)

def initial (odd : Bool) : ℂ := unitPhase (parityAxis odd)

def paritySign (odd : Bool) : ℝ := if odd then -1 else 1

@[simp] theorem initial_arg (odd : Bool) : (initial odd).arg=parityAxis odd := by
  cases odd <;> simp [initial,parityAxis]

theorem initial_conj (odd : Bool) : starRingEnd ℂ (initial odd) = paritySign odd • initial odd := by
  cases odd <;> simp [initial,parityAxis,paritySign]

/-- Initial data in upper-phase units, with the phase offset removed. -/
def continuation (k : ℝ) (A : ℂ) : ℂ :=
  stretch C.upper⁻¹ (arc C.lower k A C.lowerAngle) * unitPhase (-k*C.lowerAngle)

theorem continuation_seam (k : ℝ) (A : ℂ) :
    arc C.lower k A C.lowerAngle = arc C.upper k (C.continuation k A) C.lowerAngle := by
  change arc C.lower k A C.lowerAngle = stretch C.upper ((C.continuation k A)*_)
  rw [continuation,mul_assoc,← unitPhase_add,show -k*C.lowerAngle+k*C.lowerAngle=0 by ring,
    unitPhase_zero,mul_one,stretch_comp,mul_inv_cancel₀ C.upper_pos.ne',stretch_one]

theorem continuation_polar (odd : Bool) (k θ : ℝ) :
    arc C.upper k (C.continuation k (initial odd)) θ =
      ‖ellipsePoint (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)‖ •
      ellipsePoint C.upper (ellipsePhase (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)+k*(θ-C.lowerAngle)) := by
  have H : arc C.lower k (initial odd) C.lowerAngle = ellipsePoint C.lower (parityAxis odd+k*C.lowerAngle) := by
    rw [arc,initial,← unitPhase_add,stretch_unitPhase]
  rw [arc,continuation,H,stretch_ellipse,show C.upper⁻¹*C.lower=C.lower/C.upper by ring,
    mul_assoc,← unitPhase_add,show -k*C.lowerAngle+k*θ = k*(θ-C.lowerAngle) by ring,
    ← ellipsePhase_polar (div_pos C.lower_pos C.upper_pos) (parityAxis odd+k*C.lowerAngle)]
  rw [smul_mul_assoc,stretch_real_smul,← unitPhase_add,stretch_unitPhase]
  rw [norm_smul,unitPhase_norm,mul_one,Real.norm_eq_abs,abs_norm]

theorem upper_symmetric_iff (odd : Bool) (k : ℝ) (A : ℂ) :
    starRingEnd ℂ (arc C.upper k A π)=paritySign odd • arc C.upper k A π ↔
      (if odd then (arc C.upper k A π).re else (arc C.upper k A π).im) = 0 := by
  generalize arc C.upper k A π = z
  cases odd <;> simp only [paritySign,Bool.false_eq_true,if_false,if_true,neg_smul,one_smul]
  · constructor
    · intro h;have hh := congrArg Complex.im h;simp at hh;linarith
    · intro h;apply Complex.ext <;> simp [h]
  · constructor
    · intro h;have hh := congrArg Complex.re h;simp at hh;linarith
    · intro h;apply Complex.ext <;> simp [h]

theorem continuation_axis_iff (odd : Bool) (k : ℝ) :
    starRingEnd ℂ (arc C.upper k (C.continuation k (initial odd)) π) =
        paritySign odd • arc C.upper k (C.continuation k (initial odd)) π ↔
      ∃ j : ℤ, C.halfPhase odd k = (j:ℝ)*π := by
  rw [C.upper_symmetric_iff,C.continuation_polar]
  let q := ‖ellipsePoint (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)‖
  have hq : q ≠ 0 := norm_ne_zero_iff.mpr (ellipsePoint_ne (div_pos C.lower_pos C.upper_pos) _)
  let y := ellipsePhase (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)+k*(π-C.lowerAngle)
  have he : C.halfPhase odd k = y-parityAxis odd := by unfold halfPhase y;ring
  rw [he,show (∃ j : ℤ, y-parityAxis odd=(j:ℝ)*π) ↔ Real.sin (y-parityAxis odd)=0 by simp only [Real.sin_eq_zero_iff];exact exists_congr (fun _ => eq_comm)]
  cases odd with
  | false =>
    change (q • ellipsePoint C.upper y).im=0 ↔ Real.sin (y-0)=0
    simp [ellipsePoint,Complex.real_smul,Complex.mul_im,hq,C.upper_pos.ne']
  | true =>
    change (q • ellipsePoint C.upper y).re=0 ↔ Real.sin (y-π/2)=0
    simp [ellipsePoint,Complex.real_smul,Complex.mul_re,Real.sin_sub,hq]

/-- Roots of the parity equations yield actual nonzero periodic angular states. -/
def canonical (odd : Bool) (j : ℕ+) : C.Transfer (C.degree odd j) := by
  let k := C.degree odd j
  let A := initial odd
  let B := C.continuation k A
  have hs := C.continuation_seam k A
  have hπ := (C.continuation_axis_iff odd k).mpr ⟨(j:ℕ),by simpa [k] using C.degree_spec odd j⟩
  have hu : starRingEnd ℂ B*unitPhase (-k*(2*π)) = paritySign odd • B := by
    apply arc_injective C.upper_pos.ne' k π
    dsimp only
    rw [arc_reflect,arc_smul,show 2*π-π = π by ring];exact hπ
  have hl (θ : ℝ) : starRingEnd ℂ (arc C.lower k A (-θ))=paritySign odd • arc C.lower k A θ := by
    have H := arc_reflect C.lower k 0 A θ
    simp only [mul_zero,unitPhase_zero,mul_one,zero_sub,A,initial_conj,arc_smul] at H;exact H.symm
  have hump := arc_reflect C.upper k (2*π) B (2*π-C.lowerAngle)
  rw [hu,arc_smul,show 2*π-(2*π-C.lowerAngle)=C.lowerAngle by ring,← hs] at hump
  have lo := hl (-C.lowerAngle)
  rw [neg_neg] at lo
  exact ⟨(A,B),hs,(smul_right_injective ℂ (show paritySign odd ≠ 0 by cases odd <;> simp [paritySign])) (lo.symm.trans hump.symm)⟩

@[simp] theorem canonical_left (odd : Bool) (j : ℕ+) : (C.canonical odd j).left = initial odd := rfl
@[simp] theorem canonical_right (odd : Bool) (j : ℕ+) : (C.canonical odd j).right = C.continuation (C.degree odd j) (initial odd) := rfl

theorem canonical_nonzero (odd : Bool) (j : ℕ+) : C.canonical odd j ≠ 0 := by
  intro h;have hh := congrArg Transfer.left h
  simp only [canonical_left,Transfer.left_zero] at hh
  exact Complex.exp_ne_zero _ hh

theorem canonical_ray (odd : Bool) : ((C.canonical odd 1).value C.lowerAngle).re ≠ 0 := by
  rw [Transfer.value_left _ le_rfl,canonical_left,arc,initial,← unitPhase_add,stretch_unitPhase]
  exact C.first_stream_ray_ne odd

namespace Transfer
variable {C} {k : ℝ}

theorem parity_root {Q : C.Transfer k} {odd : Bool} (h : Q.left=initial odd) :
    ∃ j : ℤ, C.halfPhase odd k=(j:ℝ)*π := by
  have hR : Q.right = C.continuation k (initial odd) := arc_injective C.upper_pos.ne' k C.lowerAngle
    (Q.seam.symm.trans (h ▸ C.continuation_seam k _))
  have hr : Q.reflect = paritySign odd • Q := left_injective (by rw [reflect_left,left_smul,h,initial_conj])
  apply (C.continuation_axis_iff odd k).mp
  have H := Q.reflect_right_value π
  rw [hr,right_smul,arc_smul,show 2*π-π=π by ring,hR] at H;exact H.symm

def evenPart (Q : C.Transfer k) : C.Transfer k := (1/2:ℝ) • (Q+Q.reflect)
def oddPart (Q : C.Transfer k) : C.Transfer k := (1/2:ℝ) • (Q-Q.reflect)

theorem evenPart_left (Q : C.Transfer k) : Q.evenPart.left = (Q.left.re:ℂ) := by
  apply Complex.ext <;> simp [evenPart,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem oddPart_left (Q : C.Transfer k) : Q.oddPart.left = Q.left.im • Complex.I := by
  change (1/2:ℝ) • (Q.left-starRingEnd ℂ Q.left) = _
  apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> ring

theorem first_degree_of_component {Q : C.Transfer k} (hk : 0 < k) (hK : k < 3/2) (odd : Bool)
    (h : (if odd then Q.left.im else Q.left.re) ≠ 0) : k=C.degree odd 1 := by
  let r := if odd then Q.left.im else Q.left.re
  let q := if odd then Q.oddPart else Q.evenPart
  have hc : q.left=r • initial odd := by
    cases odd <;> simp [q,r,initial,parityAxis,oddPart_left,evenPart_left]
  have hl : (r⁻¹ • q).left=initial odd := by rw [left_smul,hc,smul_smul,inv_mul_cancel₀ h,one_smul]
  obtain ⟨j,hj⟩ := parity_root hl
  have hp := C.halfPhase_strictMono odd hk
  rw [halfPhase_zero,hj] at hp
  have jpos : 0 < j := by exact_mod_cast pos_of_mul_pos_left hp Real.pi_pos.le
  let n : ℕ+ := ⟨j.toNat,by omega⟩
  have hn : (n:ℝ)=(j:ℝ) := by exact_mod_cast (Int.toNat_of_nonneg jpos.le)
  have hk' : k=C.degree odd n := (C.halfPhase_strictMono odd).injective (hj.trans (by rw [C.degree_spec,hn]))
  have h₁ : n=1 := by
    by_contra hn'
    have h2 : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ (n:ℕ) by have nh := n.pos; have ne : (n:ℕ) ≠ 1 := fun hh => hn' (Subtype.ext hh);omega)
    linarith [(C.degree_bounds odd n).1]
  rwa [h₁] at hk'

end Transfer
end AngularCone
end Muskat.Two
