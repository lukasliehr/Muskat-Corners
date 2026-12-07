module

public import Muskat.Analysis.GraphCollar
public import Muskat.One.HodographExtension

@[expose] public section

/-! # Uniform lower and upper derivative bounds in the swept part of a gap -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The nonzero derivative of the holomorphic coordinate at a released point
remains quantitatively invertible in a disk of radius proportional to the gap.
All three constants depend only on the common Lipschitz bound. -/
theorem freeHodograph_collar (L : ℝ≥0) :
    ∃ η > 0, ∃ m > 0, ∃ M > 0, ∀ (S : OneFluid) (_ : LipschitzWith L (S.f 0))
      {t x : ℝ}, 0 < t → S.f 0 x < S.f t x → ∀ z ∈ below (S.f t),
      dist z (apex (S.f t) x) ≤ η * (S.f t x - S.f 0 x) →
        z ∈ sweptStrip S t ∧ m ≤ (deriv (freeHodograph S t) z).re ∧ ‖deriv (freeHodograph S t) z‖ ≤ M := by
  let K := (L:ℝ)+1
  let m := (1+(L:ℝ)^2)⁻¹
  let M := 16 * (64*K^2+1)
  have hK : 0 < K := by dsimp [K]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hM : 0 < M := by dsimp [M]; positivity
  obtain ⟨κ,hκ,hκ',hB⟩ := harmonic_lower_near_graph L m M hm hM.le
  refine ⟨κ/(4*K),by positivity,m/2,by positivity,M,hM,?_⟩
  intro S hL t x ht hgap
  let g := S.f t
  let c := apex g x
  let R := (g x-S.f 0 x)/(4*K)
  let u := freeHodographDensity S t
  have hR : 0 < R := div_pos (sub_pos.mpr hgap) (by positivity)
  have hg := graph_lipschitz S hL ht.le
  have ho : ∀ w ∈ closedBall c R, S.f 0 w.re < w.im := by
    intro w hw
    have H := graph_depth_dist hL w c
    change |(S.f 0 w.re - w.im) - (S.f 0 x - g x)| ≤ K * dist w c at H
    have hd := (le_div_iff₀ (by positivity : 0 < 4*K)).mp (mem_closedBall.mp hw)
    have hp : 0 < g x - S.f 0 x := sub_pos.mpr hgap
    linarith [(abs_le.mp H).2, mul_nonneg hK.le (dist_nonneg (x := w) (y := c))]
  have hcw : ContinuousOn u (closure (below g) ∩ closedBall c R) := by
    intro w hw
    apply (freeHodographDensity_continuousAt S ht (ho w hw.2) _).continuousWithinAt
    have hi := hw.1
    rwa [closure_below hg.continuous] at hi
  have hh : HarmonicOnNhd u (below g ∩ ball c R) :=
    (freeHodographDensity_harmonic S ht).mono (fun w hw => ⟨ho w (ball_subset_closedBall hw.2),hw.1⟩)
  have hlow : ∀ w ∈ closure (below g) ∩ closedBall c R, -M ≤ u w := by
    intro w hw
    by_cases h : w ∈ below g
    · have hnorm := freeHodograph_deriv_uniform S hL ht h (mem_closedBall.mp hw.2)
      have hn := (Complex.abs_re_le_norm (deriv (freeHodograph S t) w)).trans hnorm
      exact (abs_le.mp hn).1.trans_eq (by simp [u,freeHodographDensity,(show w.im < S.f t w.re from h)])
    · have hs : ¬w.im < S.f t w.re := h
      dsimp [u,freeHodographDensity]
      rw [if_neg hs]
      exact (neg_nonpos.mpr hM.le).trans (by positivity)
  have hfr : ∀ w ∈ frontier (below g) ∩ closedBall c R, m ≤ u w := by
    intro w hw
    have hi := hw.1
    rw [frontier_below hg.continuous] at hi
    have he : w = apex g w.re := Complex.ext rfl hi
    rw [he]
    exact freeHodographDensity_on_top S ht.le hL _
  have hc := hB hg x R hR u hcw hh hlow hfr
  intro z hz hdist
  have hrκ : dist z c ≤ κ*R := by
    convert hdist using 1
    dsimp [R,g]
    ring
  have hh' := hc z ⟨hz,mem_closedBall.mpr hrκ⟩
  have hin : dist z c ≤ R := hrκ.trans (by nlinarith [mul_le_mul_of_nonneg_right hκ' hR.le])
  refine ⟨⟨ho z (mem_closedBall.mpr hin),hz⟩,?_,freeHodograph_deriv_uniform S hL ht hz hin⟩
  simpa [u,freeHodographDensity,(show z.im < S.f t z.re from hz)] using hh'

end Muskat.Proof
