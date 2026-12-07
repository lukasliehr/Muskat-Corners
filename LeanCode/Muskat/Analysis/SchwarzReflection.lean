module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! # Holomorphic gluing across a real segment and Schwarz reflection -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric Complex
open scoped Topology Interval ComplexConjugate

namespace Muskat.Proof

/-- A continuous function holomorphic on both sides of the real axis is
holomorphic across it. Splitting a rectangle at height zero cancels its two
oppositely oriented integrals along the common edge. -/
theorem analytic_across_real {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hc : ContinuousOn f U) (hf : ∀ z ∈ U, z.im ≠ 0 → DifferentiableAt ℂ f z) :
    AnalyticOnNhd ℂ f U := by
  apply DifferentiableOn.analyticOnNhd _ hU
  apply (isConservativeOn_and_continuousOn_iff_isDifferentiableOn hU).mp ⟨?_,hc⟩
  intro z w hrect
  let h (a : ℝ) := ∫ x : ℝ in z.re..w.re, f (x + a * I)
  let v (X a b : ℝ) := ∫ y : ℝ in a..b, f (X + y * I)
  let E (a b : ℝ) := h a - h b + I • v w.re a b - I • v z.re a b
  suffices H : E z.im w.im = 0 by
    apply eq_neg_of_add_eq_zero_left
    rw [wedgeIntegral_add_wedgeIntegral_eq]
    exact H
  have sub {a b : ℝ} (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]]) :
      Rectangle ⟨z.re,a⟩ ⟨w.re,b⟩ ⊆ U := fun p hp => hrect ⟨hp.1, uIcc_subset_uIcc ha hb hp.2⟩
  have half {a b : ℝ} (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]]) (hab : 0 ∉ uIoo a b) : E a b = 0 := by
    apply integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn f ⟨z.re,a⟩ ⟨w.re,b⟩ (hc.mono (sub ha hb))
    intro p hp
    have hp' : p ∈ Rectangle ⟨z.re,a⟩ ⟨w.re,b⟩ := ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
    apply (hf p (sub ha hb hp') _).differentiableWithinAt
    exact fun h => hab (h ▸ hp.2)
  have hl := left_mem_uIcc (a := z.im) (b := w.im)
  have hr := right_mem_uIcc (a := z.im) (b := w.im)
  by_cases hz : 0 ∈ uIoo z.im w.im
  · have h₀ := uIoo_subset_uIcc_self hz
    have h1 := half hl h₀ (a := z.im) (b := 0) (by simp [uIoo,mem_Ioo] ; grind)
    have h2 := half h₀ hr (a := 0) (b := w.im) (by simp [uIoo,mem_Ioo] ; grind)
    have integ {X a b : ℝ} (hX : X ∈ [[z.re,w.re]]) (ha : a ∈ [[z.im,w.im]]) (hb : b ∈ [[z.im,w.im]]) :
        IntervalIntegrable (fun y : ℝ => f (X+y*I)) volume a b := by
      apply ContinuousOn.intervalIntegrable
      apply hc.comp (by fun_prop)
      intro y hy
      apply hrect
      simpa [Rectangle,mem_reProdIm] using (show X ∈ [[z.re,w.re]] ∧ y ∈ [[z.im,w.im]] from ⟨hX, uIcc_subset_uIcc ha hb hy⟩)
    have split (X : ℝ) (hX : X ∈ [[z.re,w.re]]) : v X z.im 0 + v X 0 w.im = v X z.im w.im :=
      intervalIntegral.integral_add_adjacent_intervals (integ hX hl h₀) (integ hX h₀ hr)
    dsimp only [E] at h1 h2 ⊢
    rw [← split w.re right_mem_uIcc, ← split z.re left_mem_uIcc, smul_add, smul_add]
    linear_combination h1 + h2
  · exact half hl hr hz

/-- Real boundary values give an analytic extension from an open lower half-disk. -/
theorem schwarz_reflect_real_formula {f : ℂ → ℂ} {a R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (a : ℂ) R ∩ {z | z.im < 0}))
    (hc : ContinuousOn f (ball (a : ℂ) R ∩ {z | z.im ≤ 0}))
    (hr : ∀ z ∈ ball (a : ℂ) R, z.im = 0 → (f z).im = 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (a : ℂ) R) ∧
      EqOn G f (ball (a : ℂ) R ∩ {z | z.im ≤ 0}) ∧
      (∀ z : ℂ, 0 < z.im → G z = conj (f (conj z))) := by
  let U := ball (a : ℂ) R
  let B := {z : ℂ | z.im ≤ 0}
  let G := B.piecewise f (conj ∘ f ∘ conj)
  have hB : IsClosed B := isClosed_le Complex.continuous_im continuous_const
  have hconj {z : ℂ} (hz : z ∈ U) : conj z ∈ U := by
    simpa [U,mem_ball] using (show dist (conj z) (conj (a : ℂ)) < R from (dist_conj_conj z a) ▸ hz)
  have hc' : ContinuousOn G U := by
    apply ContinuousOn.piecewise
    · intro z hz
      have hb₀ : z.im = 0 := by
        have hs : z ∈ B := hB.frontier_subset hz.2
        apply le_antisymm hs
        by_contra! h
        have hmem : z ∈ interior B := mem_interior_iff_mem_nhds.mpr <|
          Filter.mem_of_superset ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds h) (fun w (hw : w.im < (0:ℝ)) => (show w ∈ B from hw.le))
        exact hz.2.2 hmem
      have hzconj : conj z = z := conj_eq_iff_im.mpr hb₀
      simp [Function.comp_def,hzconj,conj_eq_iff_im.mpr (hr z hz.1 hb₀)]
    · simpa [hB.closure_eq] using hc
    · apply Complex.continuous_conj.continuousOn.comp (hc.comp Complex.continuous_conj.continuousOn _)
        (mapsTo_univ _ _)
      intro z hz
      have hcl : closure Bᶜ ⊆ {w : ℂ | 0 ≤ w.im} :=
        (isClosed_le continuous_const Complex.continuous_im).closure_subset_iff.mpr
          (fun w (hw : ¬w.im ≤ 0) => le_of_lt (lt_of_not_ge hw))
      have h₀ : 0 ≤ z.im := hcl hz.2
      exact ⟨hconj hz.1, by simpa [B] using h₀⟩
  refine ⟨G, analytic_across_real isOpen_ball hc' ?_, fun z hz => if_pos hz.2, fun z hz => if_neg (show z ∉ B from not_le.mpr hz)⟩
  intro z hz hn
  rcases lt_or_gt_of_ne hn with h | h
  · apply (hf z ⟨hz,h⟩).differentiableAt.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds h] with w hw
    exact if_pos (show w ∈ B from hw.le)
  · have hh : DifferentiableAt ℂ (conj ∘ f ∘ conj) z := differentiableAt_conj_conj_iff.mpr
      (hf _ ⟨hconj hz, by simpa using h⟩).differentiableAt
    apply hh.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds h] with w hw
    exact if_neg (show w ∉ B from not_le.mpr hw)

theorem schwarz_reflect_real {f : ℂ → ℂ} {a R : ℝ}
    (hf : AnalyticOnNhd ℂ f (ball (a : ℂ) R ∩ {z | z.im < 0}))
    (hc : ContinuousOn f (ball (a : ℂ) R ∩ {z | z.im ≤ 0}))
    (hr : ∀ z ∈ ball (a : ℂ) R, z.im = 0 → (f z).im = 0) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball (a : ℂ) R) ∧
      EqOn G f (ball (a : ℂ) R ∩ {z | z.im ≤ 0}) := by
  obtain ⟨G,hG,hGe,_⟩ := schwarz_reflect_real_formula hf hc hr
  exact ⟨G,hG,hGe⟩

end Muskat.Proof
