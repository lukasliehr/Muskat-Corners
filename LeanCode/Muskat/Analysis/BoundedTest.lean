module

public import Mathlib

@[expose] public section

/-! # Bounded products on a finite region of integration -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace Muskat.Proof

def BoundedOnRegion {α : Type*} (P : Set α) (f : α → ℝ) : Prop :=
  ∃ M ≥ 0, ∀ z ∈ P, |f z| ≤ M

namespace BoundedOnRegion
variable {α : Type*} {P : Set α} {f g : α → ℝ}

theorem const (a : ℝ) : BoundedOnRegion P (fun _ => a) := ⟨|a|,abs_nonneg _,fun _ _ => le_rfl⟩

theorem mul (hf : BoundedOnRegion P f) (hg : BoundedOnRegion P g) : BoundedOnRegion P (f*g) := by
  obtain ⟨A,hA,hf⟩ := hf; obtain ⟨B,hB,hg⟩ := hg
  exact ⟨A*B,mul_nonneg hA hB,fun x hx => (abs_mul _ _).trans_le (mul_le_mul (hf _ hx) (hg _ hx) (abs_nonneg _) hA)⟩

theorem add (hf : BoundedOnRegion P f) (hg : BoundedOnRegion P g) : BoundedOnRegion P (f+g) := by
  obtain ⟨A,hA,hf⟩ := hf; obtain ⟨B,hB,hg⟩ := hg
  exact ⟨A+B,add_nonneg hA hB,fun x hx => (abs_add_le ..).trans (add_le_add (hf _ hx) (hg _ hx))⟩

theorem sq (hf : BoundedOnRegion P f) : BoundedOnRegion P (fun x => f x^2) := by
  simpa only [pow_two,Pi.mul_def] using hf.mul hf

theorem mono (hf : BoundedOnRegion P f) {Q : Set α} (h : Q ⊆ P) : BoundedOnRegion Q f := by
  obtain ⟨A,hA,H⟩ := hf; exact ⟨A,hA,fun _ hx => H _ (h hx)⟩

theorem integrableOn_of_zero_off [MeasurableSpace α] {μ : Measure α} {K : Set α} (hm : Measurable f)
    (hK : μ K ≠ ⊤) (hk : MeasurableSet K) (h : BoundedOnRegion (K ∩ P) f)
    (hz : ∀ x ∈ K, x ∉ P → f x=0) : IntegrableOn f K μ := by
  obtain ⟨B,hB,H⟩ := h
  apply (integrableOn_const hK (C := B)).mono' hm.aestronglyMeasurable
  filter_upwards [self_mem_ae_restrict hk] with z hzk
  by_cases hp : z ∈ P
  · exact H z ⟨hzk,hp⟩
  · simpa only [hz z hzk hp,norm_zero] using hB

end BoundedOnRegion
end Muskat.Proof
