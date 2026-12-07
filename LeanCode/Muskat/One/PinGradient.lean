module

public import Muskat.One.PinHeight

@[expose] public section

/-! # Gradient control independent of the pin radius -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

theorem pin_gradient_bound {e ρ s k : ℝ} (he : 0 < e) (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (heρ : e < ρ/4) (hk : 0 < k) (hk' : k ≤ 1) {b : RealField} (v : DiskObstacle e s b)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ k^2*‖z‖^2) :
    ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ/2 → ‖fderiv ℝ v.value z‖ ≤ 640*k*‖z‖ := by
  have H' := pin_linear_height he hρ hr heρ hk hk' v H
  intro z hz hzρ
  let R := ‖z‖
  let d := R-e
  let r := min (d/2) (k*R/4)
  have hR : 0 < R := he.trans hz
  have hd : 0 < d := sub_pos.mpr hz
  have hr' : 0 < r := lt_min (half_pos hd) (by positivity)
  have hd' : r ≤ d/2 := min_le_left ..
  have hkR : r ≤ k*R/4 := min_le_right ..
  have ha : r ≤ R/4 := hkR.trans (by nlinarith [mul_le_mul_of_nonneg_right hk' hR.le])
  have env (w : ℂ) (hw : w ∈ ball z r) : e < ‖w‖ ∧ ‖w‖ < ρ ∧ ‖w‖ ≤ 2*R ∧ ‖w‖ ≤ R+r := by
    have H₁ := norm_sub_norm_le w z
    have H₂ := norm_sub_norm_le z w
    rw [norm_sub_rev z w] at H₂
    have hw' := mem_ball_iff_norm.mp hw
    change ‖w‖-R ≤ _ at H₁
    change R-‖w‖ ≤ _ at H₂
    change R < ρ/2 at hzρ
    dsimp [d] at hd'
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  let M := 48*k*R*r
  have bound (w : ℂ) (hw : w ∈ ball z r) : v.value w ∈ Icc 0 M := by
    obtain ⟨hw₁,hw₂,hw₃,hw₄⟩ := env w hw
    refine ⟨(v.bounds w).1,?_⟩
    rcases le_total (d/2) (k*R/4) with hl | hl
    · have heq : r=d/2 := min_eq_left hl
      have hh : ‖w‖-e ≤ 3*r := by dsimp [d] at heq; linarith
      calc
        _ ≤ 8*k*‖w‖*(‖w‖-e) := H' w hw₁ hw₂
        _ ≤ 8*k*(2*R)*(3*r) := by gcongr
        _ = M := by dsimp [M]; ring
    · have heq : r=k*R/4 := min_eq_right hl
      calc
        _ ≤ k^2*‖w‖^2 := H w hw₁ hw₂
        _ ≤ k^2*(2*R)^2 := by gcongr
        _ ≤ M := by dsimp [M]; rw [heq]; nlinarith [sq_nonneg (k*R)]
  have hsub : ball z r ⊆ pinDomain e := fun w hw => ⟨(env w hw).1,(env w hw).2.1.trans (by linarith)⟩
  have Hgrad := weak_poisson_gradient_bound v.continuous
    (((v.regular.differentiableOn (by decide)) _ (hsub (mem_ball_self hr'))).differentiableAt
      ((pinDomain e).isOpen.mem_nhds (hsub (mem_ball_self hr'))))
    ((Lp.memLp v.source).locallyIntegrable (by norm_num)) hr' (by dsimp [M]; positivity)
    (v.equation.mono hsub) ((v.source_bounds.and hb).mono fun _ hz => ⟨hz.1.1,hz.1.2.trans hz.2⟩) bound
  apply Hgrad.trans
  rw [show 8*(M+r^2)/r = 8*(48*k*R+r) by dsimp [M]; field_simp [hr'.ne']]
  change 48*r + 8*(48*k*R+r) ≤ 640*k*R
  nlinarith only [hkR,mul_pos hk hR]

end Muskat.Proof
