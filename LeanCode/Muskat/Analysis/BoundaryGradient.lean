module

public import Mathlib

@[expose] public section

/-! Scale-normalized derivative control from the imaginary part of a holomorphic function. -/

noncomputable section

open Set Metric Filter Function
open scoped Topology

namespace Muskat.Proof

/-- Borel--Carathéodory on the disk followed by Schwarz on its half disk. -/
theorem norm_deriv_le_of_im_near_const {G : ℂ → ℂ} {c : ℂ} {r b e : ℝ} (hr : 0 < r)
    (he : 0 < e) (hG : DifferentiableOn ℂ G (ball c r))
    (hIm : ∀ w ∈ ball c r, |(G w).im-b| ≤ e) : ‖deriv G c‖ ≤ 8*e/r := by
  let f (z : ℂ) := Complex.I * (G (c+z) - G c)
  have hc : c ∈ ball c r := mem_ball_self hr
  have hf : DifferentiableOn ℂ f (ball 0 r) := by
    refine ((hG.comp (show DifferentiableOn ℂ (fun w : ℂ => c+w) (ball 0 r) by fun_prop) ?_).sub_const _).const_mul _
    intro z hz
    simpa [mem_ball, dist_eq_norm] using hz
  have hpos : 0 < 2*e := by linarith
  have hbound : MapsTo f (ball 0 r) {w | w.re ≤ 2*e} := by
    intro w hw
    have H := hIm (c+w) (by simpa [mem_ball, dist_eq_norm] using hw)
    change (Complex.I * (G (c+w) - G c)).re ≤ _
    rw [Complex.I_mul_re, Complex.sub_im]
    linarith [(abs_le.mp H).1,(abs_le.mp (hIm c hc)).2]
  have h0 : f 0 = 0 := by simp [f]
  have hsmall : MapsTo f (ball 0 (r/2)) (closedBall (f 0) (4*e)) := by
    intro w hw
    have hh := mem_ball_zero_iff.mp hw
    have H := Complex.borelCaratheodory_zero hpos hf hbound hr (mem_ball_zero_iff.mpr (hh.trans (half_lt_self hr))) h0
    rw [h0,mem_closedBall_zero_iff]
    exact H.trans ((div_le_iff₀ (by linarith)).mpr (by nlinarith [mul_le_mul_of_nonneg_left hh.le he.le]))
  have H := Complex.norm_deriv_le_div_of_mapsTo_ball (hf.mono (ball_subset_ball (half_le_self hr.le)))
    hsmall (half_pos hr)
  have E : HasDerivAt f (Complex.I * deriv G c) 0 := by
    have gh := (hG.differentiableAt (isOpen_ball.mem_nhds hc)).hasDerivAt
    have hg' : HasDerivAt G (deriv G c) (c+0) := by rwa [add_zero]
    simpa [f, Function.comp_def] using
      ((hg'.comp 0 ((hasDerivAt_id 0).const_add c)).sub_const (G c)).const_mul Complex.I
  rw [E.deriv, norm_mul, Complex.norm_I, one_mul] at H
  linarith [show 4*e/(r/2) = 8*e/r by ring]

/-- Along the downward normal, an imaginary boundary limit forces the derivative
of the analytic function to be little-o of inverse distance. -/
theorem scaled_deriv_tendsto_zero_of_im_limit {G : ℂ → ℂ} {b : ℝ}
    (hG : DifferentiableOn ℂ G {w | w.im < 0})
    (hIm : Tendsto (fun w => (G w).im) (𝓝[{w : ℂ | w.im < 0}] 0) (𝓝 b)) :
    Tendsto (fun y : ℝ => y * ‖deriv G (-(y : ℂ)*Complex.I)‖) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨r, hr, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hIm (ε/32) (by positivity)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hr))]
    with y hy hy'
  change 0 < y at hy
  change y < r/2 at hy'
  let c := -(y : ℂ)*Complex.I
  have hcn : ‖c‖ = y := by simp [c,abs_of_pos hy]
  have him : c.im = -y := by simp [c]
  have sub : ball c (y/2) ⊆ {w : ℂ | w.im < 0} := by
    intro w hw
    have H := (le_abs_self (w-c).im).trans (Complex.abs_im_le_norm (w-c))
    rw [Complex.sub_im,him] at H
    change w.im < 0
    linarith [mem_ball_iff_norm.mp hw]
  have H := norm_deriv_le_of_im_near_const (half_pos hy) (show 0 < ε/32 by positivity)
    (hG.mono sub) (b := b) (by
      intro w hw
      have hn : dist w 0 < r := by
        have := dist_triangle w c 0
        rw [dist_zero_right c,hcn] at this
        linarith [mem_ball.mp hw]
      exact (hδ (sub hw) hn).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hy.le (norm_nonneg _))]
  have hh := (le_div_iff₀ (half_pos hy)).mp H
  change y * ‖deriv G c‖ < ε
  linarith

end Muskat.Proof
