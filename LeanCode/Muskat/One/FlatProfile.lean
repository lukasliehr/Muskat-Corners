module

public import Muskat.Analysis.SublinearMaximum
public import Muskat.One.FlatGradient

@[expose] public section

/-! # Rigidity of an entire flat-initial obstacle profile -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem tangent_translate_le {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x)
    (e : ℂ) (he : e.im = s*e.re) (z : ℂ) : P.u (z+e) ≤ P.u z := by
  let Z := flatCoordinate s a
  let A := flatStretch s
  have ha : 1 ≤ A := one_le_flatStretch _
  have hA : 0 < A := zero_lt_one.trans_le ha
  let f (z : ℂ) := P.u (z+e) - P.u z
  let U := {z | 0 < f z}
  let D := below P.current \ below P.initial
  have hm : MeasurableSet D := (isOpen_below P.current_lipschitz.continuous).measurableSet.diff (isOpen_below P.initial_lipschitz.continuous).measurableSet
  have cf : Continuous f := (P.smooth.continuous.comp (continuous_id.add continuous_const)).sub P.smooth.continuous
  have O : IsOpen U := isOpen_lt continuous_const cf
  have htrans (w : ℂ) : w+e ∈ below P.initial ↔ w ∈ below P.initial := by
    change w.im+e.im < P.initial (w.re+e.re) ↔ w.im < P.initial w.re
    rw [hi,he]; constructor <;> intro H <;> linarith
  have pos (w : ℂ) (hw : w ∈ U) : w+e ∈ below P.current := by
    rw [P.reconstruction]
    exact Or.inr ((P.nonneg w).trans_lt (sub_pos.mp (show 0 < P.u (w+e)-P.u w from hw)))
  have sub : WeakSubharmonic U f := by
    have gI : LocallyIntegrable (D.indicator fun _ => (1:ℝ)) := continuous_const.locallyIntegrable.indicator hm
    have gJ : LocallyIntegrable (fun w : ℂ => D.indicator (fun _ => (1:ℝ)) (w+e)) :=
      (continuous_const (y := (1:ℝ))).locallyIntegrable.indicator (hm.preimage (measurable_id.add measurable_const))
    have h := (P.poisson.translate e).sub P.poisson (P.smooth.continuous.comp (continuous_id.add continuous_const)).locallyIntegrable
      P.smooth.continuous.locallyIntegrable gJ gI
    apply (h.mono (subset_univ U)).subharmonic
    filter_upwards [ae_restrict_mem O.measurableSet] with w hw
    change 0 ≤ D.indicator (fun _ => (1:ℝ)) (w+e) - D.indicator (fun _ => 1) w
    by_cases h : w ∈ D
    · have h' : w+e ∈ D := ⟨pos w hw,fun hx => h.2 ((htrans w).mp hx)⟩
      simp only [indicator_of_mem h,indicator_of_mem h',sub_self,le_rfl]
    · by_cases h' : w+e ∈ D <;> simp [h,h']
  obtain ⟨B,hB,gap⟩ := flat_gap_disk P hi
  obtain ⟨G,hG,grad⟩ := flat_gradient_disk P hi
  let T := 1+‖e‖+A*(‖e‖+1)+16384*B
  have hT : 1 ≤ T := by dsimp [T]; nlinarith [norm_nonneg e,mul_nonneg hA.le (by positivity : 0 ≤ ‖e‖+1)]
  have T1 : ‖e‖ ≤ T := by dsimp [T]; linarith [mul_nonneg hA.le (by positivity : 0 ≤ ‖e‖+1)]
  have T2 : A*(‖e‖+1) ≤ T := by dsimp [T]; linarith [norm_nonneg e]
  have T3 : 16384*B ≤ T := by dsimp [T]; linarith [norm_nonneg e,mul_nonneg hA.le (by positivity : 0 ≤ ‖e‖+1)]
  have P₁ (R : ℝ) : Bornology.IsBounded (Z ⁻¹' ball 0 R) := by
    apply (isBounded_closedBall (x := (a:ℂ)*Complex.I) (r := R)).subset
    intro w hw
    have hh := mem_ball_zero_iff.mp hw
    change ‖(1-(s:ℂ)*Complex.I)*(w-(a:ℂ)*Complex.I)‖ < R at hh
    rw [norm_mul] at hh
    change A*‖w-↑a*Complex.I‖ < R at hh
    apply mem_closedBall.mpr
    rw [dist_eq_norm]
    linarith [mul_le_mul_of_nonneg_right ha (norm_nonneg (w-↑a*Complex.I))]
  have cZ : AnalyticOnNhd ℂ Z univ := fun w _ => analyticAt_const.mul (analyticAt_id.sub analyticAt_const)
  have H := sublinear_envelope_maximum Z cZ P₁ cf sub (C := 4*G*‖e‖) (by positivity) hT ?_ ?_ z
  · exact sub_nonpos.mp H
  · intro N hNT w hw
    have hN := hT.trans hNT
    have hN' : N ≤ N^3 := by nlinarith [one_le_pow₀ hN (n := 2),mul_le_mul_of_nonneg_right (one_le_pow₀ hN (n := 2)) (zero_le_one.trans hN)]
    let V := ball w (‖e‖+1)
    have hc (q : ℂ) (hq : q ∈ V) : ‖Z q‖ ≤ (2*N)^3 := by
      have hd := norm_le_norm_sub_add (Z q) (Z w)
      rw [← dist_eq_norm,flatCoordinate_dist] at hd
      have hR := mem_ball.mp hq
      change dist q w < ‖e‖+1 at hR
      change ‖Z q‖ ≤ A*dist q w + ‖Z w‖ at hd
      nlinarith [mul_le_mul_of_nonneg_left hR.le hA.le,T2.trans hNT]
    have bound (q : ℂ) (hq : q ∈ V) := grad (2*N) (by linarith) q (hc q hq)
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (fun q _ => P.smooth.differentiable (by decide) q) bound
      (convex_ball w (‖e‖+1)) (mem_ball_self (by positivity)) (show w+e ∈ V by simp [V,mem_ball,dist_eq_norm])
    simp only [add_sub_cancel_left] at hh
    change f w ≤ _
    dsimp [f]
    linarith [le_abs_self (P.u (w+e)-P.u w),show |P.u (w+e)-P.u w| ≤ G*(2*N)^2*‖e‖ from hh]
  · intro N hNT w hw hwN
    have hcl : closure U ⊆ (fun z : ℂ => z+e) ⁻¹' closure (below P.current) :=
      (isClosed_closure.preimage (continuous_id.add continuous_const)).closure_subset_iff.mpr (fun z hz => subset_closure (pos z hz))
    have H := hcl hw
    change w+e ∈ closure (below P.current) at H
    rw [closure_below P.current_lipschitz.continuous] at H
    change w.im+e.im ≤ P.current (w.re+e.re) at H
    have hN := hT.trans hNT
    have hN' : N ≤ N^3 := by nlinarith [mul_le_mul_of_nonneg_right (one_le_pow₀ hN (n := 2)) (zero_le_one.trans hN)]
    have Hx : |w.re+e.re| ≤ (2*N)^3 := (abs_add_le ..).trans (by
      nlinarith [(flatCoordinate_horizontal s a w).trans hwN,e.abs_re_le_norm,T1.trans hNT])
    have bound := gap (2*N) (by linarith) (w.re+e.re) Hx
    rw [hi] at bound
    change (flatCoordinate s a w).im ≤ N^3/4096
    rw [flatCoordinate_im]
    nlinarith [mul_le_mul_of_nonneg_right (T3.trans hNT) (sq_nonneg N),he]

/-- Any affine-initial entire profile is invariant under every translation
parallel to its initial line. -/
theorem flat_tangent_invariance {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x)
    (e : ℂ) (he : e.im = s*e.re) (z : ℂ) : P.u (z+e) = P.u z := by
  apply le_antisymm (tangent_translate_le P hi e he z)
  simpa using tangent_translate_le P hi (-e) (by simp [he]) (z+e)

/-- Classification of the limiting free graph from a flat initial graph.
Its slope equals the old slope, with the offset fixed by its value at zero. -/
theorem flat_profile_graph {L : ℝ≥0} (P : GraphObstacle L) {s a : ℝ} (hi : P.initial = fun x => a+s*x) :
    P.current = fun x => P.current 0+s*x := by
  have he (e z : ℂ) (h : e.im = s*e.re) : z+e ∈ below P.current ↔ z ∈ below P.current := by
    rw [P.reconstruction]
    change ((z+e).im < P.initial (z+e).re ∨ 0 < P.u (z+e)) ↔ z.im < P.initial z.re ∨ 0 < P.u z
    rw [flat_tangent_invariance P hi e h,hi,Complex.add_im,Complex.add_re,h]
    constructor <;> rintro (hh|hh) <;> first | exact Or.inr hh | exact Or.inl (by linarith)
  funext x
  let e : ℂ := ⟨x,s*x⟩
  apply le_antisymm
  · by_contra! h
    have H := (he e (apex P.current 0) rfl).mp (by simpa [e,apex,below,add_comm] using h)
    exact (lt_irrefl (P.current 0)) H
  · by_contra! h
    let z : ℂ := ⟨0,P.current x-s*x⟩
    have hz : z ∈ below P.current := by change P.current x-s*x < P.current 0; linarith
    have H := (he e z rfl).mpr hz
    change P.current x-s*x+s*x < P.current (0+x) at H
    simp at H

end Muskat.Proof
