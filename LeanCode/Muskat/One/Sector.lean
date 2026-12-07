import Muskat.One.Growth

/-! # Immediate release at differentiable graph points

The squaring map doubles a sector of opening `π/3` in its parameter plane.
The real part of the cube is harmonic, positive inside this parameter sector,
and zero on its sides. On the central ray the resulting cubic pressure bound
is incompatible with the quartic upper bound forced by continued contact.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- Real harmonic functions on the plane pull back along holomorphic maps. -/
private theorem harmonic_pullback {p : ℂ → ℝ} {F : ℂ → ℂ} {x : ℂ}
    (hp : HarmonicAt p (F x)) (hF : AnalyticAt ℂ F x) : HarmonicAt (p ∘ F) x := by
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.mp hp.eventually
  obtain ⟨P, hP, hEq⟩ := HarmonicOnNhd.exists_analyticOnNhd_ball_re_eq (fun y hy => hB hy)
  have hx : F x ∈ ball (F x) r := mem_ball_self hr
  apply (harmonicAt_congr_nhds (f₂ := fun w => (P (F w)).re) ?_).mpr
    (((hP _ hx).comp hF).harmonicAt_re)
  filter_upwards [hF.continuousAt (ball_mem_nhds (F x) hr)] with y hy
  exact (hEq hy).symm

private def sectorCore : Set ℂ := {w | 0 < w.re ∧ 3*w.im^2 < w.re^2}
private def sectorClosed : Set ℂ := {w | 0 ≤ w.re ∧ 3*w.im^2 ≤ w.re^2}

private theorem core_open : IsOpen sectorCore :=
  (isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt (continuous_const.mul (Complex.continuous_im.pow 2)) (Complex.continuous_re.pow 2))

private theorem closed_sector : IsClosed sectorClosed :=
  (isClosed_le continuous_const Complex.continuous_re).inter
    (isClosed_le (continuous_const.mul (Complex.continuous_im.pow 2)) (Complex.continuous_re.pow 2))

private theorem core_subset : sectorCore ⊆ sectorClosed := fun _ h => ⟨h.1.le, h.2.le⟩

private theorem cube_real (w : ℂ) : (w^3).re = w.re * (w.re^2 - 3*w.im^2) := by
  simp [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem pos_cube_core {w : ℂ} (hw : w ∈ sectorClosed) (hp : 0 < (w^3).re) : w ∈ sectorCore := by
  rw [cube_real] at hp
  rcases mul_pos_iff.mp hp with h | h
  · exact ⟨h.1, sub_pos.mp h.2⟩
  · exact (h.1.not_ge hw.1).elim

/-- An embedded sector of opening `2π/3`, described by a quadratic parametrization,
forces at least cubic growth in its parameter along its central ray. -/
theorem pressure_sector_lower {g : ℝ → ℝ} {p : ℂ → ℝ} (hp : IsPressure p (below g))
    {c n : ℂ} {R : ℝ} (hR : 0 < R)
    (hsector : ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ R → 0 ≤ w.re → 3*w.im^2 ≤ w.re^2 →
      c+n*w^2 ∈ below g) : ∃ k > 0, ∀ r ∈ Ioo 0 R, k*r^3 ≤ p (c+n*(r : ℂ)^2) := by
  let F (w : ℂ) := c + n*w^2
  let arc := sectorClosed ∩ sphere 0 R
  let U := sectorCore ∩ ball 0 R
  have O : IsOpen U := core_open.inter isOpen_ball
  have hf : Continuous (p ∘ F) := hp.1.comp (by dsimp [F]; fun_prop)
  have hc : closure U ⊆ sectorClosed ∩ closedBall 0 R :=
    (closed_sector.inter isClosed_closedBall).closure_subset_iff.mpr
      (fun _ hw => ⟨core_subset hw.1, ball_subset_closedBall hw.2⟩)
  have K : IsCompact arc := (isCompact_sphere (0 : ℂ) R).inter_left closed_sector
  have hn : arc.Nonempty := by
    refine ⟨(R : ℂ), ⟨?_, ?_⟩, ?_⟩
    · exact hR.le
    · simp [sq_nonneg]
    · simp [abs_of_pos hR]
  obtain ⟨y, hy, hmin⟩ := K.exists_isMinOn hn hf.continuousOn
  have hyR : ‖y‖ = R := by simpa [mem_sphere] using hy.2
  have hpy := hp.2.2.1 (F y) (hsector y (hyR ▸ hR) hyR.le hy.1.1 hy.1.2)
  let k := p (F y) / (R^3+1)
  have hden : 0 < R^3 + 1 := by positivity
  have hk : 0 < k := div_pos hpy hden
  have hkR : k * R^3 ≤ p (F y) := by
    have H : k * (R^3+1) = p (F y) := div_mul_cancel₀ _ hden.ne'
    linarith
  let b (w : ℂ) := k * (w^3).re
  have har : HarmonicOnNhd (b - p ∘ F) U := by
    intro w hw
    have hw' : 0 < ‖w‖ := norm_pos_iff.mpr (fun h => hw.1.1.ne' (by simp [h]))
    have he := hsector w hw' (by simpa using (mem_ball.mp hw.2).le) hw.1.1.le hw.1.2.le
    exact (((show AnalyticAt ℂ (fun a : ℂ => a^3) w by fun_prop).harmonicAt_re).const_smul (c := k)).sub
      (harmonic_pullback (hp.2.1 _ he) (by dsimp [F]; fun_prop))
  have cb : Continuous b := by dsimp [b]; fun_prop
  have hm := boundedHarmonicComparison_of_harmonic (cb.sub hf).continuousOn har
  have hb : ∀ w ∈ frontier U, (b - p ∘ F) w ≤ 0 := by
    intro w hw
    have hs := hc (frontier_subset_closure hw)
    change k * (w^3).re - p (F w) ≤ 0
    by_cases h : 0 < (w^3).re
    · have hnot := (O.frontier_eq ▸ hw : w ∈ closure U \ U).2
      have hwc := pos_cube_core hs.1 h
      have hR' : ‖w‖ = R := by
        have hl : ‖w‖ ≤ R := by simpa using hs.2
        exact le_antisymm hl (le_of_not_gt fun hlt => hnot ⟨hwc, by simpa using hlt⟩)
      have hyw := hmin (show w ∈ arc from ⟨hs.1, by simpa [mem_sphere] using hR'⟩)
      have hnorm := (le_abs_self _).trans (Complex.abs_re_le_norm (w^3))
      rw [norm_pow, hR'] at hnorm
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hnorm hk.le).trans (hkR.trans hyw))
    · exact sub_nonpos.mpr ((mul_nonpos_of_nonneg_of_nonpos hk.le (le_of_not_gt h)).trans (pressure_nonneg hp _))
  refine ⟨k, hk, fun r hr => ?_⟩
  have hw : (r : ℂ) ∈ U := by
    refine ⟨⟨hr.1, ?_⟩, ?_⟩
    · simpa using sq_pos_of_pos hr.1
    · simpa [mem_ball, abs_of_pos hr.1] using hr.2
  have H := hm U O (isBounded_ball.subset inter_subset_right) Subset.rfl (fun _ => 0) continuousOn_const
    (harmonicOnNhd_const 0) hb r hw
  change b r - p (F r) ≤ 0 at H
  simpa [b,F, ← Complex.ofReal_pow] using sub_nonpos.mp H

/-- A differentiable graph contains a truncated sector about the inward normal. -/
theorem sector_of_hasDerivAt {g : ℝ → ℝ} {x m : ℝ} (hg : HasDerivAt g m x) :
    ∃ (n : ℂ) (R : ℝ), 0 < R ∧ ∀ w : ℂ, 0 < ‖w‖ → ‖w‖ ≤ R → 0 ≤ w.re →
      3*w.im^2 ≤ w.re^2 → apex g x + n*w^2 ∈ below g := by
  let n : ℂ := ⟨m, -1⟩
  let F (w : ℂ) := apex g x + n*w^2
  let ε := 1 / (4 * (‖n‖+1))
  have he : 0 < ε := by dsimp [ε]; positivity
  have hd : ε * ‖n‖ ≤ 1 / 4 := by
    have H : ε * (4*(‖n‖+1)) = 1 := div_mul_cancel₀ _ (by positivity)
    linarith
  have htend : Tendsto (fun w : ℂ => (F w).re) (𝓝 0) (𝓝 x) := by
    have H : Continuous (fun w : ℂ => (F w).re) := by dsimp [F]; fun_prop
    simpa [F,apex] using (H.continuousAt (x := 0)).tendsto
  obtain ⟨R, hR, hB⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (htend (hg.isLittleO.bound he))
  refine ⟨n, R, hR, fun w hw hwR _ hwcone => ?_⟩
  have hh := hB (show w ∈ closedBall 0 R by simpa using hwR)
  change |g (F w).re - g x - ((F w).re - x) * m| ≤ ε * |(F w).re-x| at hh
  have heq : (F w).re-x = (n*w^2).re := by simp [F,apex]
  rw [heq] at hh
  have hnorm := (n*w^2).abs_re_le_norm
  rw [norm_mul, norm_pow] at hnorm
  have hbound : ε * |(n*w^2).re| ≤ (1/4) * ‖w‖^2 := by
    calc
      _ ≤ ε * (‖n‖ * ‖w‖^2) := mul_le_mul_of_nonneg_left hnorm he.le
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hd (sq_nonneg _)
  have hs : ‖w‖^2 / 2 ≤ (w^2).re := by
    rw [Complex.sq_norm, Complex.normSq_apply, pow_two, Complex.mul_re]
    nlinarith
  have hgap : m * (n*w^2).re - (n*w^2).im = (1+m^2)*(w^2).re := by
    simp [Complex.mul_re, Complex.mul_im,n]
    ring
  have hgap' := mul_nonneg (sq_nonneg m) (show 0 ≤ (w^2).re by nlinarith [sq_nonneg ‖w‖])
  change g x + (n*w^2).im < g (F w).re
  have hh' := (abs_le.mp (hh.trans hbound)).1
  nlinarith [sq_pos_of_pos hw]

/-- The order bounds and quadratic growth of increments force immediate release
from a graph point having a differentiable tangent. -/
theorem strict_lift_of_differentiable (S : OneFluid) {s t x : ℝ} (hs : 0 ≤ s) (hst : s < t)
    (hg : DifferentiableAt ℝ (S.f s) x) : S.f s x < S.f t x := by
  let c := apex (S.f s) x
  obtain ⟨n, R, hR, hcore⟩ := sector_of_hasDerivAt hg.hasDerivAt
  obtain ⟨k, hk, hlow⟩ := pressure_sector_lower (S.pressure s hs) hR hcore
  by_contra hn
  have hc : c ∉ below (S.f t) := hn
  have H (r : ℝ) (hr : r ∈ Ioo 0 R) : (t-s)*k ≤ (16*‖n‖^2)*r := by
    have h₁ := mul_le_mul_of_nonneg_left (hlow r hr) (sub_nonneg.mpr hst.le)
    have h₂ := pressure_quadratic_at_contact S hs hst hc (c+n*(r : ℂ)^2)
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1] at h₂
    apply le_of_mul_le_mul_right (a := r^3) _ (pow_pos hr.1 3)
    nlinarith [h₁.trans h₂]
  have hlim : Tendsto (fun r : ℝ => (16*‖n‖^2)*r) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).const_mul (16*‖n‖^2))
  have impossible : (t-s)*k ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with r h0 hr
    exact H r ⟨h0,hr⟩
  exact (mul_pos (sub_pos.mpr hst) hk).not_ge impossible

/-- The waiting graph has no finite spatial derivative at its pinned apex before first release. -/
theorem waiting_nondiff (S : OneFluid) {t x : ℝ} (ht : 0 ≤ t) (hT : t < S.releaseTime x) :
    ¬ DifferentiableAt ℝ (S.f t) x := by
  intro hg
  obtain ⟨s, hts, hsT⟩ := exists_between hT
  have hl := strict_lift_of_differentiable S ht hts hg
  rw [contact_before_release S ht hT, contact_before_release S (ht.trans hts.le) hsT] at hl
  exact hl.false

end Muskat.Proof
