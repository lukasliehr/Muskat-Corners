module

public import Mathlib

@[expose] public section

/-! # Minimization by a quadratic midpoint estimate

This formulation works on affine boundary classes: the norm used to estimate
the distance of two competitors may be related to the gradient by Poincaré.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Metric
open scoped Topology

namespace Muskat.Proof

theorem existsUnique_minimum_of_midpoint {E : Type*} [MetricSpace E] [CompleteSpace E]
    {K : Set E} (hK : IsClosed K) (hn : K.Nonempty) {J : E → ℝ}
    (hc : ContinuousOn J K) (hb : BddBelow (J '' K)) {c : ℝ} (hpos : 0 < c)
    (mid : ∀ x ∈ K, ∀ y ∈ K, ∃ z ∈ K, J z ≤ (J x + J y)/2 - c * dist x y ^ 2) :
    ∃! x, x ∈ K ∧ IsMinOn J K x := by
  let m := sInf (J '' K)
  have hlo (x) (hx : x ∈ K) : m ≤ J x := csInf_le hb (mem_image_of_mem J hx)
  have near (n : ℕ) : ∃ x ∈ K, J x < m + 1/((n:ℝ)+1) := by
    have hh : m < m + 1/((n:ℝ)+1) := lt_add_of_pos_right _ (by positivity)
    obtain ⟨z,⟨x,hx,rfl⟩,hz⟩ := exists_lt_of_csInf_lt (hn.image J) hh
    exact ⟨x,hx,hz⟩
  choose u hu hJu using near
  have ht : Tendsto (fun n : ℕ => 1/((n:ℝ)+1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hCau : CauchySeq u := by
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually_lt_const
      (show 0 < c * ε^2 by positivity))
    refine ⟨N, fun i hi j hj => ?_⟩
    obtain ⟨z,hz,hcost⟩ := mid _ (hu i) _ (hu j)
    have hlt : dist (u i) (u j)^2 < ε^2 := by
      by_contra! h
      nlinarith [hlo z hz, hJu i, hJu j, hN i hi, hN j hj, mul_le_mul_of_nonneg_left h hpos.le]
    exact lt_of_not_ge (fun h => hlt.not_ge (sq_le_sq' (by linarith [dist_nonneg (x := u i) (y := u j)]) h))
  obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hCau
  have hxK := hK.mem_of_tendsto hx (Eventually.of_forall hu)
  have he : J x = m := by
    have hcomp := (hc x hxK).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hx,Eventually.of_forall hu⟩)
    have hupper : Tendsto (fun n : ℕ => m + 1/((n:ℝ)+1)) atTop (𝓝 m) := by
      simpa using (tendsto_const_nhds.add ht : Tendsto _ _ (𝓝 (m+0)))
    exact le_antisymm (le_of_tendsto_of_tendsto' hcomp hupper fun n => (hJu n).le) (hlo x hxK)
  refine ⟨x, ⟨hxK, isMinOn_iff.mpr (fun z hz => he ▸ hlo z hz)⟩, ?_⟩
  rintro y ⟨hy,hmin⟩
  obtain ⟨z,hz,hm⟩ := mid _ hxK _ hy
  have hyle := isMinOn_iff.mp hmin x hxK
  have hd : dist x y ^ 2 ≤ 0 := by
    by_contra! hp
    nlinarith [hlo z hz, mul_pos hpos hp]
  exact (dist_eq_zero.mp (by nlinarith [dist_nonneg (x := x) (y := y)])).symm

end Muskat.Proof
