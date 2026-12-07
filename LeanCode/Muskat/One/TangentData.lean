module

public import Muskat.One.BlowupCompact

@[expose] public section

/-! # The initial cone and contact blow-up subsequences -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The two linear flanks of the limiting initial cone. -/
def tangentGraph (mL mR x : ℝ) : ℝ := if x ≤ 0 then mL*x else mR*x

theorem tangentGraph_mul_pos (mL mR x : ℝ) {r : ℝ} (hr : 0 < r) :
    tangentGraph mL mR (r*x) = r*tangentGraph mL mR x := by
  by_cases hx : x ≤ 0
  · simp [tangentGraph,hx,mul_nonpos_of_nonneg_of_nonpos hr.le hx]; ring
  · simp [tangentGraph,hx,not_le.mpr (mul_pos hr (lt_of_not_ge hx))]; ring

/-- The one-sided derivative limits of `InitialSides` give the uniform first
order expansion by the two-flank cone. -/
theorem initial_tangent_error {g : ℝ → ℝ} {x mL mR : ℝ} (cg : Continuous g) (hs : InitialSides g x mL mR)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      |g (x+h) - g x - tangentGraph mL mR h| ≤ ε*|h| := by
  obtain ⟨⟨r,hr,hsm⟩,hl,hr'⟩ := hs
  obtain ⟨a,ha,ha'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hl ε hε
  obtain ⟨b,hb,hb'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hr' ε hε
  refine ⟨min r (min a b),lt_min hr (lt_min ha hb),fun h hδ => ?_⟩
  have hdR := hδ.trans_le (min_le_left _ _)
  have hdA := (hδ.trans_le (min_le_right _ _)).trans_le (min_le_left _ _)
  have hdB := (hδ.trans_le (min_le_right _ _)).trans_le (min_le_right _ _)
  rcases lt_trichotomy h 0 with hneg | rfl | hpos
  · obtain ⟨y,hy,hd⟩ := exists_deriv_eq_slope (f := g) (show x+h < x by linarith) cg.continuousOn (fun y hy => by
      apply ((hsm.differentiableOn (by simp)).differentiableAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds _)).differentiableWithinAt
      exact Or.inl ⟨by linarith [neg_abs_le h,hy.1],hy.2⟩)
    have he := ha' hy.2 (by rw [Real.dist_eq,abs_of_neg (sub_neg.mpr hy.2)]; linarith [neg_abs_le h,hy.1])
    rw [Real.dist_eq] at he
    rw [eq_div_iff (by linarith)] at hd
    have H := mul_le_mul_of_nonneg_right he.le (abs_nonneg h)
    rw [← abs_mul] at H
    have H' : g (x+h)-g x - mL*h = (deriv g y - mL)*h := by linarith
    simpa [tangentGraph,hneg.le,H'] using H
  · simp [tangentGraph]
  · obtain ⟨y,hy,hd⟩ := exists_deriv_eq_slope (f := g) (show x < x+h by linarith) cg.continuousOn (fun y hy => by
      apply ((hsm.differentiableOn (by simp)).differentiableAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds _)).differentiableWithinAt
      exact Or.inr ⟨hy.1,by linarith [le_abs_self h,hy.2]⟩)
    have he := hb' hy.1 (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]; linarith [le_abs_self h,hy.2])
    rw [Real.dist_eq] at he
    rw [eq_div_iff (by linarith)] at hd
    have H := mul_le_mul_of_nonneg_right he.le (abs_nonneg h)
    rw [← abs_mul] at H
    have H' : g (x+h)-g x - mR*h = (deriv g y - mR)*h := by linarith
    simpa [tangentGraph,hpos.not_ge,H'] using H

theorem initial_tangent_limit {g : ℝ → ℝ} {x mL mR : ℝ} (cg : Continuous g) (hs : InitialSides g x mL mR)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r l (𝓝 0)) :
    TendstoLocallyUniformly (fun n => rescaleGraph g (apex g x) (r n)) (tangentGraph mL mR) l := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:ℝ)
  let D := |R|+1
  have hD : 0 < D := by dsimp [D]; positivity
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,H⟩ := initial_tangent_error cg hs (div_pos hε hD)
  filter_upwards [hlim (Iio_mem_nhds (div_pos hδ hD))] with n hn y hy
  have hy' : |y| < D := by
    have H := mem_ball_zero_iff.mp (hR hy)
    dsimp [D]; linarith [le_abs_self R,show |y| < R from H]
  have hsz : |r n*y| < δ := by
    rw [abs_mul,abs_of_pos (hr n)]
    have HE := (lt_div_iff₀ hD).mp (show r n < δ/D from hn)
    linarith [mul_lt_mul_of_pos_left hy' (hr n)]
  have h := H (r n*y) hsz
  rw [tangentGraph_mul_pos mL mR y (hr n),abs_mul,abs_of_pos (hr n)] at h
  rw [Real.dist_eq,abs_sub_comm]
  change |(g (x+r n*y)-g x)/(r n)-tangentGraph mL mR y| < ε
  rw [div_sub' (hr n).ne',abs_div,abs_of_pos (hr n),div_lt_iff₀ (hr n)]
  have hh := mul_lt_mul_of_pos_left hy' (div_pos hε hD)
  rw [div_mul_cancel₀ _ hD.ne'] at hh
  nlinarith [mul_lt_mul_of_pos_left hh (hr n)]

/-- Actual subsequential `C¹` blow-up at a pinned initial apex. The limiting
initial graph is the prescribed two-flank cone, irrespective of the selected
positive scales. -/
theorem contact_blowup (S : Muskat.OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t x mL mR : ℝ} (ht : 0 < t) (hpin : S.f t x = S.f 0 x) (hside : InitialSides (S.f 0) x mL mR)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    let c := apex (S.f 0) x
    ∃ (Q : GraphObstacle L) (σ : ℕ → ℕ), StrictMono σ ∧ Q.initial = tangentGraph mL mR ∧ Q.current 0 = 0 ∧
      TendstoLocallyUniformly (fun n => rescaleGraph (S.f t) c (r (σ n))) Q.current atTop ∧
      TendstoLocallyUniformly (fun n => rescaleField (witness S t) c (r (σ n))) Q.u atTop ∧
      TendstoLocallyUniformly (fun n => fderiv ℝ (rescaleField (witness S t) c (r (σ n)))) (fderiv ℝ Q.u) atTop := by
  intro c
  let P (n : ℕ) := (OneFluid.profile S hL ht).rescale c (hr n)
  have i0 (n : ℕ) : (P n).initial 0 = 0 := by simp [P,GraphObstacle.rescale,OneFluid.profile,rescaleGraph,c,apex]
  have c0 (n : ℕ) : (P n).current 0 = 0 := by simp [P,GraphObstacle.rescale,OneFluid.profile,rescaleGraph,c,apex,hpin]
  obtain ⟨Q,σ,hσ,hI,hC,hu,hDu⟩ := GraphObstacle.compactness P (M := 0) (by simp [i0]) (by simp [c0])
  refine ⟨Q,σ,hσ,?_,?_,hC,hu,hDu⟩
  · funext y
    apply tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.mpr hI).tendsto_at (mem_univ y))
    exact (tendstoLocallyUniformlyOn_univ.mpr (initial_tangent_limit hL.continuous hside (fun n => hr (σ n))
      (hlim.comp hσ.tendsto_atTop))).tendsto_at (mem_univ y)
  · apply tendsto_nhds_unique ((tendstoLocallyUniformlyOn_univ.mpr hC).tendsto_at (mem_univ 0))
    simp [c0]

end Muskat.Proof
