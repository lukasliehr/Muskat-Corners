module

public import Muskat.Analysis.Halfplane
public import Muskat.Analysis.Weak

@[expose] public section

/-! # Harmonic comparison near a Lipschitz graph

A logarithmic pole a short distance above the graph makes the influence of
outer-circle data uniformly small near a boundary point.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology NNReal

namespace Muskat.Proof

/-- A lower bound on the graph propagates into a uniformly sized portion of
every disk, provided the harmonic function has a common lower bound in the disk. -/
theorem harmonic_lower_near_graph (L : ℝ≥0) (m M : ℝ) (hm : 0 < m) (hM : 0 ≤ M) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1/4 ∧ ∀ {g : ℝ → ℝ} (hg : LipschitzWith L g) (x R : ℝ) (hR : 0 < R)
      (u : ℂ → ℝ), let c := apex g x
      ContinuousOn u (closure (below g) ∩ closedBall c R) →
      HarmonicOnNhd u (below g ∩ ball c R) →
      (∀ w ∈ closure (below g) ∩ closedBall c R, -M ≤ u w) →
      (∀ w ∈ frontier (below g) ∩ closedBall c R, m ≤ u w) →
      ∀ w ∈ below g ∩ closedBall c (κ*R), m/2 ≤ u w := by
  let K := (L : ℝ)+1
  have hK : 1 ≤ K := by dsimp [K]; linarith [L.coe_nonneg]
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hlog : 0 ≤ Real.log (2*K) := Real.log_nonneg (by linarith)
  let ε := m/(2*(Real.log (2*K)+1))
  have hε : 0 < ε := div_pos hm (by positivity)
  have heq : ε * (2*(Real.log (2*K)+1)) = m := div_mul_cancel₀ _ (by positivity)
  let E := Real.exp ((M+m)/ε)
  have hE : 1 ≤ E := Real.one_le_exp (by positivity)
  let κ := 1/(4*E)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκ' : κ ≤ 1/4 := by dsimp [κ]; apply div_le_div_of_nonneg_left (by norm_num) (by norm_num); linarith
  refine ⟨κ,hκ,hκ',?_⟩
  intro g hg x R hR u c hu hh hlow hfr w hw
  let ρ := κ*R
  have hρ : 0 < ρ := mul_pos hκ hR
  have hρ' : ρ ≤ R/4 := by dsimp [ρ]; linarith [mul_le_mul_of_nonneg_right hκ' hR.le]
  have hρE : ρ*(4*E) = R := by dsimp [ρ,κ]; field_simp
  let p : ℂ := ⟨x,g x + ρ⟩
  have hcp : dist c p = ρ := by simp [c,p,apex,Complex.dist_eq_re_im,Real.sqrt_sq_eq_abs,abs_of_pos hρ]
  have hd (v : ℂ) (hv : v ∈ closure (below g)) : ρ ≤ K * dist v p := by
    change v ∈ closure (below g) at hv
    rw [closure_below hg.continuous] at hv
    change v.im ≤ g v.re at hv
    have H := hg.dist_le_mul v.re x
    rw [Real.dist_eq,Real.dist_eq] at H
    have ha := Complex.abs_re_le_norm (v-p)
    have hb := Complex.abs_im_le_norm (v-p)
    rw [← dist_eq_norm,Complex.sub_re] at ha
    rw [← dist_eq_norm,Complex.sub_im] at hb
    change |v.re-x| ≤ dist v p at ha
    change |v.im-(g x+ρ)| ≤ dist v p at hb
    dsimp [K]
    linarith [mul_le_mul_of_nonneg_left ha L.coe_nonneg, le_abs_self (g v.re-g x), neg_abs_le (v.im-(g x+ρ))]
  let W := below g ∩ ball c R
  have hcl : closure W ⊆ closure (below g) ∩ closedBall c R :=
    (isClosed_closure.inter isClosed_closedBall).closure_subset_iff.mpr (fun _ hv => ⟨subset_closure hv.1, ball_subset_closedBall hv.2⟩)
  let b (v : ℂ) := Real.log (K/ρ * dist v p)
  have hscale : 0 < K/ρ := div_pos hK₀ hρ
  have hpos (v : ℂ) (hv : v ∈ closure (below g)) : 1 ≤ K/ρ * dist v p := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ, one_mul]
    exact hd v hv
  have hc : ContinuousOn b (closure W) :=
    ((continuous_const.mul (continuous_id.dist continuous_const)).continuousOn).log
      (fun v hv => (zero_lt_one.trans_le (hpos v (hcl hv).1)).ne')
  have hhar : HarmonicOnNhd b W := by
    intro v hv
    have hb : ∀ v, b v = Real.log ‖((K/ρ : ℝ) : ℂ)*(v-p)‖ := fun v => by
      simp [b,dist_eq_norm,abs_of_pos hK₀,abs_of_pos hρ]
    rw [funext hb]
    apply AnalyticAt.harmonicAt_log_norm (by fun_prop)
    have h := hpos v (subset_closure hv.1)
    apply mul_ne_zero (by exact_mod_cast hscale.ne') (sub_ne_zero.mpr ?_)
    intro hvp
    norm_num [hvp] at h
  have hmaj (v : ℂ) (hv : v ∈ frontier W) : m-ε*b v ≤ u v := by
    rcases frontier_inter_subset (below g) (ball c R) hv with h | h
    · have hbn := Real.log_nonneg (hpos v (frontier_subset_closure h.1))
      exact le_trans (sub_le_self _ (mul_nonneg hε.le hbn)) (hfr v ⟨h.1,closure_ball_subset_closedBall h.2⟩)
    · have hvR := mem_sphere.mp (frontier_ball_subset_sphere h.2)
      have htri := dist_triangle v p c
      rw [hvR,dist_comm p c,hcp] at htri
      have he : E ≤ K/ρ * dist v p := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hρ]
        nlinarith [mul_le_mul_of_nonneg_right hK (dist_nonneg (x := v) (y := p))]
      have hlog' := (Real.le_log_iff_exp_le (zero_lt_one.trans_le (hpos v h.1))).2 he
      have hmul := (div_le_iff₀ hε).mp hlog'
      change M + m ≤ b v * ε at hmul
      linarith [hlow v ⟨h.1, frontier_subset_closure h.2 |> closure_ball_subset_closedBall⟩]
  have hcmp := boundedHarmonicComparison_of_harmonic
    (continuousOn_const.sub (hc.const_mul ε)) ((harmonicOnNhd_const m).sub (hhar.const_smul (c := ε)))
  have hWI : w ∈ W := ⟨hw.1, mem_ball.mpr (by have hw' : dist w c ≤ ρ := hw.2; linarith)⟩
  have bound := hcmp W ((isOpen_below hg.continuous).inter isOpen_ball) (isBounded_ball.subset inter_subset_right)
    Subset.rfl u (hu.mono hcl) hh hmaj w hWI
  change m - ε*b w ≤ u w at bound
  have hdist := dist_triangle w c p
  rw [hcp] at hdist
  have hb : b w ≤ Real.log (2*K) := by
    apply Real.log_le_log (zero_lt_one.trans_le (hpos w (subset_closure hw.1)))
    rw [div_mul_eq_mul_div, div_le_iff₀ hρ]
    have hw' : dist w c ≤ ρ := hw.2
    nlinarith [mul_le_mul_of_nonneg_left (show dist w p ≤ 2*ρ by linarith) hK₀.le]
  linarith [mul_le_mul_of_nonneg_left hb hε.le]

end Muskat.Proof
