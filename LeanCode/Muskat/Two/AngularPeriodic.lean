module

public import Muskat.Two.AngularODE
public import Muskat.Two.AngularRadialGrowth

@[expose] public section

/-! # The real vector space of periodic two-arc transfer states -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology

namespace Muskat.Two

@[simp] theorem stretch_zero (m : ℝ) : stretch m 0=0 := by apply Complex.ext <;> simp [stretch]
theorem stretch_add (m : ℝ) (z w : ℂ) : stretch m (z+w)=stretch m z+stretch m w := by
  apply Complex.ext <;> simp [stretch,mul_add]
theorem stretch_comp (m n : ℝ) (z : ℂ) : stretch m (stretch n z) = stretch (m*n) z := by
  apply Complex.ext <;> simp [stretch,mul_assoc]
@[simp] theorem stretch_one (z : ℂ) : stretch 1 z=z := by apply Complex.ext <;> simp [stretch]
theorem stretch_injective {m : ℝ} (hm : m ≠ 0) : Function.Injective (stretch m) := by
  intro z w h
  have H := congrArg (stretch m⁻¹) h
  simpa [stretch_comp,hm] using H

namespace AngularRadial
@[simp] theorem arc_zero (m k θ : ℝ) : arc m k 0 θ=0 := by simp [arc]
theorem arc_add (m k : ℝ) (A B : ℂ) (θ : ℝ) : arc m k (A+B) θ=arc m k A θ+arc m k B θ := by
  simp [arc,add_mul,stretch_add]
theorem arc_smul (m k r : ℝ) (A : ℂ) (θ : ℝ) : arc m k (r • A) θ=r • arc m k A θ := by
  rw [arc,arc,smul_mul_assoc,stretch_real_smul]
theorem arc_injective {m : ℝ} (hm : m ≠ 0) (k θ : ℝ) : Function.Injective (fun A => arc m k A θ) := by
  intro A B h
  exact (mul_left_inj' (Complex.exp_ne_zero _)).mp (stretch_injective hm h)

theorem arc_reflect (m k c : ℝ) (A : ℂ) (θ : ℝ) :
    arc m k ((starRingEnd ℂ A)*unitPhase (-k*c)) θ = starRingEnd ℂ (arc m k A (c-θ)) := by
  rw [arc,arc,mul_assoc,← unitPhase_add]
  have h : stretch m (starRingEnd ℂ (A*unitPhase (k*(c-θ)))) = starRingEnd ℂ (stretch m (A*unitPhase (k*(c-θ)))) := by
    exact (show stretch m (starRingEnd ℂ (A*unitPhase (k*(c-θ)))) = starRingEnd ℂ (stretch m (A*unitPhase (k*(c-θ)))) by
      apply Complex.ext <;> simp [stretch] <;> ring)
  rw [← h,map_mul,← unitPhase_neg,show -k*c+k*θ = -(k*(c-θ)) by ring]

end AngularRadial

namespace AngularCone
open AngularRadial
variable (C : AngularCone)

def transferSpace (k : ℝ) : Submodule ℝ (ℂ × ℂ) where
  carrier := {P | arc C.lower k P.1 C.lowerAngle = arc C.upper k P.2 C.lowerAngle ∧
    arc C.lower k P.1 (-C.lowerAngle) = arc C.upper k P.2 (2*π-C.lowerAngle)}
  zero_mem' := by simp
  add_mem' {p q} hp hq := by
    change _ = _ ∧ _ = _ at hp hq ⊢
    simpa [arc_add,hp.1,hp.2,hq.1,hq.2]
  smul_mem' r P hP := by
    change _ = _ ∧ _ = _ at hP ⊢
    simp only [Prod.smul_fst,Prod.smul_snd,arc_smul,hP.1,hP.2,and_self]

abbrev Transfer (k : ℝ) := ↥(C.transferSpace k)

namespace Transfer
variable {C} {k : ℝ}

def left (Q : C.Transfer k) : ℂ := (Q:ℂ × ℂ).1
def right (Q : C.Transfer k) : ℂ := (Q:ℂ × ℂ).2

theorem seam (Q : C.Transfer k) : arc C.lower k Q.left C.lowerAngle = arc C.upper k Q.right C.lowerAngle := Q.2.1
theorem periodic (Q : C.Transfer k) : arc C.lower k Q.left (-C.lowerAngle) = arc C.upper k Q.right (2*π-C.lowerAngle) := Q.2.2

theorem left_injective : Function.Injective (left (C:=C) (k:=k)) := by
  intro P Q hpq
  have hq : P.right=Q.right := arc_injective C.upper_pos.ne' k C.lowerAngle (P.seam.symm.trans (hpq ▸ Q.seam))
  exact Subtype.ext (Prod.ext hpq hq)

@[simp] theorem left_zero : (0 : C.Transfer k).left = 0 := rfl
@[simp] theorem right_zero : (0 : C.Transfer k).right = 0 := rfl
@[simp] theorem left_add (P Q : C.Transfer k) : (P+Q).left = P.left+Q.left := rfl
@[simp] theorem right_add (P Q : C.Transfer k) : (P+Q).right = P.right+Q.right := rfl
@[simp] theorem left_smul (r : ℝ) (Q : C.Transfer k) : (r • Q).left = r • Q.left := rfl
@[simp] theorem right_smul (r : ℝ) (Q : C.Transfer k) : (r • Q).right = r • Q.right := rfl

theorem left_ne {Q : C.Transfer k} (h : Q ≠ 0) : Q.left ≠ 0 := fun he => h (left_injective he)
theorem right_ne {Q : C.Transfer k} (h : Q ≠ 0) : Q.right ≠ 0 := by
  intro hh
  have H := Q.seam;rw [hh,arc_zero,← arc_zero C.lower k C.lowerAngle] at H
  exact left_ne h (arc_injective C.lower_pos.ne' k C.lowerAngle H)

def value (Q : C.Transfer k) (θ : ℝ) : ℂ :=
  if θ ≤ C.lowerAngle then arc C.lower k Q.left θ else arc C.upper k Q.right θ

theorem value_continuous (Q : C.Transfer k) : Continuous Q.value := by
  unfold value
  exact Continuous.if_le (arc_continuous ..) (arc_continuous ..) continuous_id continuous_const (fun θ h => h ▸ Q.seam)

theorem value_left (Q : C.Transfer k) {θ : ℝ} (h : θ ≤ C.lowerAngle) : Q.value θ = arc C.lower k Q.left θ := if_pos h

theorem value_right (Q : C.Transfer k) {θ : ℝ} (h : C.lowerAngle ≤ θ) : Q.value θ = arc C.upper k Q.right θ := by
  rcases h.eq_or_lt with rfl|h
  · exact (Q.value_left le_rfl).trans Q.seam
  · exact if_neg h.not_ge

theorem value_ne {Q : C.Transfer k} (h : Q ≠ 0) (θ : ℝ) : Q.value θ ≠ 0 := by
  rw [value];split
  · intro H; exact left_ne h (arc_injective C.lower_pos.ne' k θ (H.trans (arc_zero ..).symm))
  · intro H; exact right_ne h (arc_injective C.upper_pos.ne' k θ (H.trans (arc_zero ..).symm))

def valueLinear (θ : ℝ) : C.Transfer k →ₗ[ℝ] ℂ where
  toFun Q := Q.value θ
  map_add' P Q := by by_cases h : θ ≤ C.lowerAngle <;> simp [value,h,arc_add]
  map_smul' r Q := by by_cases h : θ ≤ C.lowerAngle <;> simp only [value,h,ite_true,ite_false,left_smul,right_smul,arc_smul,RingHom.id_apply]

theorem value_periodic (Q : C.Transfer k) : Q.value (-C.lowerAngle)=Q.value (2*π-C.lowerAngle) := by
  rw [Q.value_left (by linarith [C.angle_pos]),Q.value_right (by linarith [C.angle_lt,Real.pi_pos])]
  exact Q.periodic

/-- Reflection about the lower bisector on the first arc and the opposite
bisector on the second arc. -/
def reflect (Q : C.Transfer k) : C.Transfer k :=
  ⟨(starRingEnd ℂ Q.left,starRingEnd ℂ Q.right*unitPhase (-k*(2*π))),by
    have low (θ : ℝ) : arc C.lower k (starRingEnd ℂ Q.left) θ = starRingEnd ℂ (arc C.lower k Q.left (-θ)) := by
      simpa [unitPhase] using arc_reflect C.lower k 0 Q.left θ
    constructor
    · change arc C.lower k (starRingEnd ℂ Q.left) _ = arc _ _ (_*_) _
      rw [low,arc_reflect,Q.periodic]
    · change arc C.lower k (starRingEnd ℂ Q.left) _ = arc _ _ (_*_) _
      rw [low,arc_reflect,neg_neg]
      rw [show 2*π-(2*π-C.lowerAngle) = C.lowerAngle by ring,Q.seam]⟩

@[simp] theorem reflect_left (Q : C.Transfer k) : Q.reflect.left = starRingEnd ℂ Q.left := rfl
theorem reflect_right_value (Q : C.Transfer k) (θ : ℝ) :
    arc C.upper k Q.reflect.right θ = starRingEnd ℂ (arc C.upper k Q.right (2*π-θ)) := arc_reflect ..

end Transfer
end AngularCone
end Muskat.Two
