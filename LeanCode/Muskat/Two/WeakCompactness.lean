module

public import Muskat.Two.WeakEnergy

@[expose] public section

/-! Simultaneous weak sequential compactness on a countable family of
Hilbert spaces. Only the closed spans of the sequences must be separable. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric TopologicalSpace
open scoped Topology

namespace Muskat.Two

/-- Weak convergence against every vector in a real Hilbert space. -/
def WeakTends {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x : ℕ → E) (y : E) : Prop :=
  ∀ v : E, Tendsto (fun n => inner ℝ (x n) v) atTop (𝓝 (inner ℝ y v))

theorem WeakTends.pair_strong {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x v : ℕ → E} {y z : E} (hx : WeakTends x y) (hv : Tendsto v atTop (𝓝 z))
    {C : ℝ} (hC : ∀ n, ‖x n‖ ≤ C) :
    Tendsto (fun n => inner ℝ (x n) (v n)) atTop (𝓝 (inner ℝ y z)) := by
  have hh : Tendsto (fun n => inner ℝ (x n) (v n-z)) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (.of_forall fun n => (norm_inner_le_norm (𝕜 := ℝ) (x n) _).trans
      (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)))
    simpa [sub_self] using (hv.sub_const z).norm.const_mul C
  have h := (hx z).add hh
  simpa only [inner_sub_right,add_sub_cancel,add_zero] using h

/-- A common subsequence converges weakly on every member of a countable
family of real Hilbert spaces, preserving each individual radius bound. -/
theorem weakHilbertFamily {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)]
    [∀ k, InnerProductSpace ℝ (E k)] [∀ k, CompleteSpace (E k)]
    (u : ∀ k, ℕ → E k) (R : ℕ → ℝ) (hR : ∀ k n, ‖u k n‖ ≤ R k) :
    ∃ (s : ℕ → ℕ) (v : ∀ k, E k), StrictMono s ∧
      ∀ k, ‖v k‖ ≤ R k ∧ WeakTends (u k ∘ s) (v k) := by
  let V (k) := (Submodule.span ℝ (Set.range (u k))).topologicalClosure
  have hclosed (k) : IsClosed (V k : Set (E k)) := Submodule.isClosed_topologicalClosure _
  letI (k : ℕ) : CompleteSpace (V k) := @IsClosed.completeSpace_coe _ _ _ _ (hclosed k)
  letI (k : ℕ) : SeparableSpace (V k) := ((Set.countable_range (u k)).isSeparable.span (R := ℝ)).closure.separableSpace
  let v (k n : ℕ) : V k := ⟨u k n,(Submodule.span ℝ (Set.range (u k))).le_topologicalClosure
    (Submodule.subset_span (mem_range_self n))⟩
  let d (k) := InnerProductSpace.toDual ℝ (V k)
  let K (k : ℕ) : Set (WeakDual ℝ (V k)) := WeakDual.toStrongDual ⁻¹' closedBall 0 (R k)
  have hc (k) : IsCompact (K k) := WeakDual.isCompact_closedBall _ _
  letI (k : ℕ) : CompactSpace (K k) := isCompact_iff_compactSpace.mp (hc k)
  letI (k : ℕ) : MetrizableSpace (K k) := WeakDual.metrizable_of_isCompact ℝ _ _ (hc k)
  let U (n : ℕ) (k : ℕ) : K k := ⟨StrongDual.toWeakDual (d k (v k n)),by
    change dist (d k (v k n)) 0 ≤ R k
    rw [dist_zero_right,(d k).norm_map]
    exact hR k n⟩
  obtain ⟨L,_,s,hs,hlim⟩ := (isCompact_univ : IsCompact (univ : Set (∀ k, K k))).tendsto_subseq
    (fun n => mem_univ (U n))
  let Ulim (k : ℕ) : V k := (d k).symm (WeakDual.toStrongDual (L k).val)
  have he (k) (v' : V k) : Tendsto (fun n => inner ℝ (v k (s n)) v') atTop
      (𝓝 (inner ℝ (Ulim k) v')) := by
    have hh := (WeakDual.eval_continuous v').continuousAt.tendsto.comp
      ((continuous_subtype_val.comp (continuous_apply k)).continuousAt.tendsto.comp hlim)
    change Tendsto (fun n => (d k (v k (s n))) v') atTop (𝓝 ((L k).val v')) at hh
    have hV : inner ℝ (Ulim k) v' = (L k).val v' := by
      change ((d k) (Ulim k)) v' = _
      rw [show (d k) (Ulim k) = WeakDual.toStrongDual (L k).val from (d k).apply_symm_apply _]
      rfl
    simpa only [hV,d,InnerProductSpace.toDual_apply_apply] using hh
  refine ⟨s,fun k => (Ulim k : E k),hs,?_⟩
  intro k
  constructor
  · have H := (L k).property
    change dist _ 0 ≤ R k at H
    rw [dist_zero_right (WeakDual.toStrongDual (L k).val : StrongDual ℝ (V k))] at H
    exact ((d k).symm.norm_map _).trans_le H
  · intro z
    let A : V k →L[ℝ] ℝ := ((innerSL ℝ) z).comp (V k).subtypeL
    let z' := (d k).symm A
    have hz (x : V k) : inner ℝ x z' = inner ℝ (x : E k) z := by
      rw [real_inner_comm z' x,real_inner_comm z (x : E k)]
      change (d k z') x = A x
      exact congrArg (fun L : StrongDual ℝ (V k) => L x) ((d k).apply_symm_apply A)
    simpa only [hz,v,Function.comp_apply] using he k z'

theorem WeakTends.norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : ℕ → E} {y : E} (hx : WeakTends x y) {C : ℝ} (hC : ∀ᶠ n in atTop, ‖x n‖ ≤ C) :
    ‖y‖ ≤ C := by
  have h := le_of_tendsto (hx y) (hC.mono fun n hn =>
    (real_inner_le_norm (x n) y).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
  rw [real_inner_self_eq_norm_sq] at h
  by_cases hn : ‖y‖ = 0
  · obtain ⟨n,hn'⟩ := hC.exists
    exact hn.trans_le ((norm_nonneg (x n)).trans hn')
  · exact (mul_le_mul_iff_left₀ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hn))).mp (by simpa only [sq] using h)

end Muskat.Two
