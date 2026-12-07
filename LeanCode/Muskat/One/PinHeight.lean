module

public import Muskat.One.LocalObstacleGradient

@[expose] public section

/-! # Height and gradient in a collar of the pin -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

theorem pinAnnulus_log {e R s : ℝ} (he : 0 < e) (hR : e < R) (hR' : R < 5/2)
    (he' : e ≤ 1/2) {b : RealField} (v : DiskObstacle e s b) {M : ℝ}
    (houter : ∀ z : ℂ, ‖z‖ = R → v.value z ≤ M) :
    ∀ z : ℂ, e < ‖z‖ → ‖z‖ < R →
      v.value z ≤ M/(log R-log e)*(log ‖z‖-log e) := by
  let U := {z : ℂ | e < ‖z‖ ∧ ‖z‖ < R}
  have ho : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hU : U ⊆ pinDomain e := fun _ h => ⟨h.1,h.2.trans hR'⟩
  have hcl : closure U ⊆ {z : ℂ | e ≤ ‖z‖ ∧ ‖z‖ ≤ R} := by
    refine closure_minimal ?_ ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
    exact fun z hz => ⟨le_of_lt (show e < ‖z‖ from hz.1),le_of_lt (show ‖z‖ < R from hz.2)⟩
  let B (z : ℂ) := M/(log R-log e)*(log ‖z‖-log e)
  have hc : ContinuousOn B (closure U) := continuousOn_const.mul
    ((continuous_norm.continuousOn.log (fun z hz => (he.trans_le (hcl hz).1).ne')).sub continuousOn_const)
  have bh : HarmonicOnNhd B U := fun z hz =>
    (((AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z) analyticAt_id
      (norm_pos_iff.mp (he.trans hz.1))).sub (harmonicAt_const _)).const_smul (c := M/(log R-log e)))
  have sub := (v.equation.mono hU).subharmonic (ae_restrict_of_ae (v.source_bounds.mono fun _ hz => hz.1))
  have cmp := weak_bounded_maximum ho (isBounded_ball.subset (show U ⊆ ball 0 R from fun _ hz => mem_ball_zero_iff.mpr hz.2))
    (v.continuous.continuousOn.sub hc) (weakSubharmonic_sub_harmonic ho v.continuous.continuousOn sub bh) (by
      intro z hz
      have hh := hcl (frontier_subset_closure hz)
      have hn := (ho.frontier_eq ▸ hz : z ∈ closure U \ U).2
      have hd : log R-log e ≠ 0 := (sub_pos.mpr (log_lt_log he hR)).ne'
      change v.value z-M/(log R-log e)*(log ‖z‖-log e) ≤ 0
      by_cases hi : e < ‖z‖
      · have ho' : ‖z‖ = R := hh.2.eq_of_not_lt (fun h => hn ⟨hi,h⟩)
        rw [ho',div_mul_cancel₀ _ hd]; exact sub_nonpos.mpr (houter z ho')
      · have heq : ‖z‖ = e := hh.1.antisymm' (le_of_not_gt hi)
        rw [v.boundary z (fun h => hi h.1),capLift_inner s (heq ▸ he'),heq,sub_self,mul_zero,sub_zero])
  exact fun z hi ho => sub_nonpos.mp (cmp z ⟨hi,ho⟩)

/-- Under a quadratic bootstrap the zero pin has a linear barrier with
slope proportional to its radius, uniformly in the pin size. -/
theorem pin_linear_height {e ρ s k : ℝ} (he : 0 < e) (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (heρ : e < ρ/4) (hk : 0 < k) (hk' : k ≤ 1) {b : RealField} (v : DiskObstacle e s b)
    (H : ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ k^2*‖z‖^2) :
    ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ 8*k*‖z‖*(‖z‖-e) := by
  let R := e*(1+k)
  have hR : e < R := by dsimp [R]; nlinarith [mul_pos he hk]
  have hRρ : R < ρ := by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left hk' he.le]
  have hRall : R < 5/2 := by linarith
  have D : log R-log e = log (1+k) := by
    dsimp [R]; rw [log_mul he.ne' (by positivity)]; ring
  have hlog : k/2 ≤ log (1+k) := by
    have H₁ := one_sub_inv_le_log_of_pos (show 0 < 1+k by linarith)
    apply le_trans _ H₁
    rw [← one_div,le_sub_iff_add_le]
    field_simp [show 0 < 1+k by linarith]
    nlinarith [mul_le_mul_of_nonneg_right hk' hk.le]
  have hL : 0 < log (1+k) := (half_pos hk).trans_le hlog
  let M := 4*k^2*e^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hu := pinAnnulus_log he hR hRall (by linarith : e ≤ 1/2) v (M := M) (by
    intro z hz
    have hh := H z (hz ▸ hR) (hz ▸ hRρ)
    rw [hz] at hh
    have hR' : R ≤ 2*e := by dsimp [R]; nlinarith [mul_le_mul_of_nonneg_left hk' he.le]
    apply hh.trans
    have hh' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ (he.trans hR).le (by positivity)).mpr hR') (sq_nonneg k)
    dsimp [M]; nlinarith only [hh'])
  intro z hz hzρ
  by_cases h : ‖z‖ < R
  · have H' := hu z hz h
    rw [D,← log_div (he.trans hz).ne' he.ne'] at H'
    have h₁ := log_le_sub_one_of_pos (div_pos (he.trans hz) he)
    have h₂ : ‖z‖/e-1 = (‖z‖-e)/e := by field_simp [he.ne']
    rw [h₂] at h₁
    have h₃ : M/log (1+k) ≤ 8*k*e^2 := by
      apply (div_le_iff₀ hL).mpr
      dsimp [M]
      nlinarith only [mul_le_mul_of_nonneg_left hlog (show 0 ≤ 8*k*e^2 by positivity)]
    apply H'.trans
    apply (mul_le_mul_of_nonneg_left h₁ (div_nonneg hM hL.le)).trans
    apply (mul_le_mul_of_nonneg_right h₃ (div_nonneg (sub_nonneg.mpr hz.le) he.le)).trans
    rw [show 8*k*e^2*((‖z‖-e)/e)=8*k*e*(‖z‖-e) by field_simp [he.ne']]
    gcongr
  · have hK : k*‖z‖ ≤ 2*(‖z‖-e) := by
      have hh : e*k ≤ ‖z‖-e := by dsimp [R] at h; linarith [le_of_not_gt h]
      nlinarith only [hh,mul_le_mul_of_nonneg_right hk' (sub_nonneg.mpr hz.le)]
    exact (H z hz hzρ).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hK (mul_nonneg hk.le (norm_nonneg z)),
        mul_nonneg (mul_nonneg hk.le (norm_nonneg z)) (sub_nonneg.mpr hz.le)])

end Muskat.Proof
