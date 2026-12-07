module

public import Muskat.Two.AngularLeading

@[expose] public section

/-! # Two-mode selection from degree-one winding -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two.AngularCone
open AngularRadial

variable (C : AngularCone)

theorem first_degrees_distinct (hμ : C.lower ≠ C.upper) : C.degree false 1 ≠ C.degree true 1 := by
  rcases lt_or_gt_of_ne hμ with h|h
  · have H := C.first_interlacing.2 h;exact (H.1.trans H.2).ne'
  · have H := C.first_interlacing.1 h;exact (H.1.trans H.2).ne

namespace Transfer
variable {C}

theorem first_even_scalar {Q : C.Transfer (C.degree false 1)} (hμ : C.lower ≠ C.upper) :
    Q = Q.left.re • C.canonical false 1 := by
  have hk : C.degree false 1 < 3/2 := by have H := (C.degree_bounds false 1).2;norm_num at H;linarith
  have hz : Q.left.im=0 := by
    by_contra hn
    exact C.first_degrees_distinct hμ (first_degree_of_component (Q:=Q) (C.degree_pos ..) hk true hn)
  apply left_injective;rw [left_smul,canonical_left];apply Complex.ext <;> simp [initial,parityAxis,hz]

theorem first_odd_scalar {Q : C.Transfer (C.degree true 1)} (hμ : C.lower ≠ C.upper) :
    Q = Q.left.im • C.canonical true 1 := by
  have hk : C.degree true 1 < 3/2 := by have H := (C.degree_bounds true 1).2;norm_num at H;linarith
  have hz : Q.left.re=0 := by
    by_contra hn
    exact (C.first_degrees_distinct hμ).symm (first_degree_of_component (Q:=Q) (C.degree_pos ..) hk false hn)
  apply left_injective;rw [left_smul,canonical_left];apply Complex.ext <;> simp [initial,parityAxis,hz]

theorem first_alternatives {k : ℝ} {Q : C.Transfer k} (hn : Q ≠ 0) (hk : 0 < k) (hK : k < 3/2) :
    k=C.degree false 1 ∨ k=C.degree true 1 := by
  by_cases hr : Q.left.re=0
  · exact Or.inr (first_degree_of_component (Q:=Q) hk hK true (fun hi => Q.left_ne hn (Complex.ext hr hi)))
  · exact Or.inl (first_degree_of_component (Q:=Q) hk hK false hr)

@[simp] theorem loop_smul {k : ℝ} (Q : C.Transfer k) (r : ℝ) : (r • Q).loop=r • Q.loop := by
  ext x
  change valueLinear _ (r • Q) = r • valueLinear _ Q
  rw [map_smul]

end Transfer

namespace LogSolution
variable {C} (S : C.LogSolution)

/-- A polynomially growing normalized conjugate coordinate with degree-one
winding is exactly a real combination of the first even and odd cone modes. -/
theorem two_modes (hμ : C.lower ≠ C.upper)
    (hwind : ∀ t, windingNumber (S.traceLoop t) 0=1) :
    ∃ cₑ cₒ : ℝ, ∀ t : ℝ, S.traceLoop t =
      (Real.exp (C.degree false 1*t)*cₑ) • (C.canonical false 1).loop +
      (Real.exp (C.degree true 1*t)*cₒ) • (C.canonical true 1).loop := by
  classical
  have hzero (γ : C(I,ℂ)) : (0:ℝ) • γ = 0 := by ext x;change (0:ℝ) • γ x=0;simp
  obtain ⟨s,Q,hQ,h⟩ := S.grouped_expansion
  rcases s.eq_empty_or_nonempty with rfl|hs
  · exact ⟨0,0,fun t => by simpa [hzero] using h t⟩
  let K := s.max' hs
  have hK := (Q K).winding_error (hQ K (s.max'_mem hs)).2
  rw [S.leading_winding (fun k hk => (hQ k hk).2) hs h hwind] at hK
  norm_num at hK
  have hmax : K < 3/2 := by have HH := (abs_lt.mp hK).1;linarith
  let e := C.degree false 1
  let o := C.degree true 1
  have hne : e ≠ o := C.first_degrees_distinct hμ
  let a := (Q e).left.re
  let b := (Q o).left.im
  refine ⟨if e∈s then a else 0,if o∈s then b else 0,fun t => ?_⟩
  rw [h t]
  have hinc (k : ℝ) (hk : k ∈ s) : k=e ∨ k=o :=
    Transfer.first_alternatives (hQ k hk).2 (hQ k hk).1 ((s.le_max' k hk).trans_lt hmax)
  let E := Real.exp (e*t) • (Q e).loop
  let O := Real.exp (o*t) • (Q o).loop
  have H : ∑ k ∈ s,Real.exp (k*t) • (Q k).loop = (if e∈s then E else 0)+(if o∈s then O else 0) := by
    rw [← Finset.sum_ite_eq' s e (fun _ => E),← Finset.sum_ite_eq' s o (fun _ => O),← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    rcases hinc k hk with rfl|rfl <;> simp [E,O,hne,hne.symm]
  rw [H]
  have he : (Q e).loop = a • (C.canonical false 1).loop := by
    change (Q e).loop = (Q e).left.re • _
    exact (congrArg Transfer.loop (Transfer.first_even_scalar (Q:=Q e) hμ)).trans (Transfer.loop_smul ..)
  have ho : (Q o).loop = b • (C.canonical true 1).loop := by
    exact (congrArg Transfer.loop (Transfer.first_odd_scalar (Q:=Q o) hμ)).trans (Transfer.loop_smul ..)
  simp only [E,O,he,ho,smul_smul]
  by_cases hₑ : e∈s <;> by_cases hₒ : o∈s <;> simp [hₑ,hₒ,e,o,hzero]

end LogSolution
end Muskat.Two.AngularCone
