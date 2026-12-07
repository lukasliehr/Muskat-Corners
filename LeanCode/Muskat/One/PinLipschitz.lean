module

public import Muskat.One.PinGradient

@[expose] public section

/-! # A Lipschitz bound that also crosses the circular pin -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

theorem pin_local_lipschitz {e ρ s k : ℝ} (he : 0 < e) (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (heρ : e < ρ/4) (hk : 0 < k) (hk' : k ≤ 1) {b : RealField} (v : DiskObstacle e s b)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ k^2*‖z‖^2)
    {p : ℂ} (hp : 0 < ‖p‖) (hpρ : ‖p‖ < ρ/4) :
    ∀ x ∈ ball p (‖p‖/2), ∀ y ∈ ball p (‖p‖/2),
      |v.value x-v.value y| ≤ (1280*k*‖p‖)*dist x y := by
  let C := 1280*k*‖p‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hball {z : ℂ} (hz : z ∈ ball p (‖p‖/2)) : ‖z‖ ≤ 2*‖p‖ ∧ ‖z‖ < ρ/2 := by
    have hh := norm_sub_norm_le z p
    have H := mem_ball_iff_norm.mp hz
    constructor <;> linarith
  intro x hx y hy
  let I := segment ℝ x y
  have hin : I ⊆ ball p (‖p‖/2) := (convex_ball p _).segment_subset hx hy
  by_cases h : ∀ z ∈ I, e < ‖z‖
  · have hd (z : ℂ) (hz : z ∈ I) : DifferentiableAt ℝ v.value z := by
      have hh : z ∈ pinDomain e := ⟨h z hz,by linarith [(hball (hin hz)).2]⟩
      exact ((v.regular.differentiableOn (by decide)) _ hh).differentiableAt ((pinDomain e).isOpen.mem_nhds hh)
    have hL : LipschitzOnWith ⟨C,hC⟩ v.value I := (convex_segment x y).lipschitzOnWith_of_nnnorm_fderiv_le hd (by
      intro z hz
      change ‖fderiv ℝ v.value z‖ ≤ C
      apply (pin_gradient_bound he hρ hr heρ hk hk' v hb H z (h z hz) (hball (hin hz)).2).trans
      have H' := mul_le_mul_of_nonneg_left (hball (hin hz)).1 (show 0 ≤ 640*k by positivity)
      dsimp [C]; linarith)
    exact hL.dist_le_mul x (left_mem_segment ..) y (right_mem_segment ..)
  · push_neg at h
    obtain ⟨z,hz,hze⟩ := h
    have hz₁ : dist z x ≤ dist x y := (convex_closedBall x (dist x y)).segment_subset
      (mem_closedBall_self dist_nonneg) (mem_closedBall.mpr (dist_comm y x).le) hz
    have hz₂ : dist z y ≤ dist x y := (convex_closedBall y (dist x y)).segment_subset
      (mem_closedBall.mpr le_rfl) (mem_closedBall_self dist_nonneg) hz
    have bound (w : ℂ) (hw : w ∈ ball p (‖p‖/2)) (hdist : dist z w ≤ dist x y) :
        v.value w ≤ C*dist x y := by
      by_cases hh : e < ‖w‖
      · have hd : ‖w‖-e ≤ dist x y := by
          have hdiff := norm_sub_norm_le w z
          rw [← dist_eq_norm,dist_comm w z] at hdiff
          linarith
        have hK : 8*k*‖w‖ ≤ C := by
          have H := mul_le_mul_of_nonneg_left (hball hw).1 (show 0 ≤ 8*k by positivity)
          dsimp [C]; nlinarith only [H,mul_nonneg hk.le hp.le]
        exact (pin_linear_height he hρ hr heρ hk hk' v H w hh (by linarith [(hball hw).2])).trans
          (mul_le_mul hK hd (sub_nonneg.mpr hh.le) hC)
      · rw [v.boundary w (fun h => hh h.1),capLift_inner s (by linarith [le_of_not_gt hh])]
        exact mul_nonneg hC dist_nonneg
    exact abs_le.mpr ⟨by linarith [bound y hy hz₂,(v.bounds x).1], by linarith [bound x hx hz₁,(v.bounds y).1]⟩

end Muskat.Proof
