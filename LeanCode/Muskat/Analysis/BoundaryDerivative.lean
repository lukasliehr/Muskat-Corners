module

public import Muskat.Analysis.PoissonDisk

import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # A boundary derivative bound for a half-disk map -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Real Complex
open scoped Topology

namespace Muskat.Proof

/-- The lower Poisson bound in a disk in terms of distance to the center. -/
theorem harmonic_disk_lower {u : ℂ → ℝ} {c z : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd u (closedBall c R)) (hn : ∀ w ∈ sphere c R, 0 ≤ u w)
    (hz : z ∈ ball c R) : (R-dist z c)/(R+dist z c) * u c ≤ u z := by
  let r := dist z c
  let factor : ℝ := (R-r)/(R+r)
  have hr : r < R := hz
  have hr' : 0 ≤ r := dist_nonneg
  have hpos : 0 < R+r := by linarith
  have he : circleAverage (fun w => factor • u w) c R = factor * u c := by
    rw [circleAverage_fun_smul, HarmonicOnNhd.circleAverage_eq (hu.mono (by simp [abs_of_pos hR]))]
    rfl
  rw [← poissonIntegral_reproduces hz hu]
  change factor * u c ≤ circleAverage (fun w => poissonKernel c z w * u w) c R
  rw [← he]
  have hcu := hu.continuousOn.mono sphere_subset_closedBall
  apply circleAverage_mono ((hcu.const_smul factor).circleIntegrable hR.le)
    (((continuousOn_poissonKernel hz).mul hcu).circleIntegrable hR.le)
  intro w hw
  rw [abs_of_pos hR] at hw
  apply mul_le_mul_of_nonneg_right _ (hn _ hw)
  unfold poissonKernel
  rw [show w-c-(z-c) = w-z by abel, ← dist_eq_norm, ← dist_eq_norm, ← dist_eq_norm, mem_sphere.mp hw]
  have h1 := dist_triangle w c z
  rw [mem_sphere.mp hw, dist_comm c z] at h1
  have h2 := dist_triangle w z c
  rw [mem_sphere.mp hw] at h2
  have hwz : 0 < dist w z := by change dist z c < R at hr; linarith
  apply (le_div_iff₀ (sq_pos_of_pos hwz)).mpr
  have hfactor : 0 ≤ factor := div_nonneg (sub_nonneg.mpr hr.le) hpos.le
  have hle : dist w z ^ 2 ≤ (R+r)^2 := (sq_le_sq₀ hwz.le hpos.le).mpr h1
  apply le_trans (mul_le_mul_of_nonneg_left hle hfactor)
  have hfactoreq : factor * (R+r) = R-r := div_mul_cancel₀ _ hpos.ne'
  change factor * (R+r)^2 ≤ R^2-r^2
  linear_combination (R+r)*hfactoreq

/-- A holomorphic function that maps the lower half of a disk strictly below its
real diameter has nonzero derivative at the center when its real trace is real. -/
theorem deriv_ne_zero_of_halfdisk {G : ℂ → ℂ} {a R : ℝ} (hR : 0 < R)
    (hG : AnalyticOnNhd ℂ G (ball (a : ℂ) R))
    (hs : ∀ z ∈ ball (a : ℂ) R, z.im < 0 → (G z).im < 0)
    (hb : ∀ z ∈ ball (a : ℂ) R, z.im = 0 → (G z).im = 0) : deriv G a ≠ 0 := by
  let v (z : ℂ) := -(G z).im
  let l (y : ℝ) : ℂ := ⟨a,-y⟩
  let d := R/4
  have hd : 0 < d := by dsimp [d]; linarith
  have h0 : l 0 = (a : ℂ) := by apply Complex.ext <;> simp [l]
  have hdist (y b : ℝ) : dist (l y) (l b) = |y-b| := by
    simp [l,dist_eq_re_im,Real.sqrt_sq_eq_abs, neg_add_eq_sub, abs_sub_comm]
  have Bsub : closedBall (l d) d ⊆ ball (a : ℂ) R := by
    intro w hw
    apply mem_ball.mpr
    have H := dist_triangle w (l d) (l 0)
    rw [hdist, h0, sub_zero, abs_of_pos hd] at H
    have HH := mem_closedBall.mp hw
    dsimp [d] at H HH
    linarith
  have hv : HarmonicOnNhd v (closedBall (l d) d) := fun w hw => (hG w (Bsub hw)).harmonicAt_im.neg
  have hn : ∀ w ∈ sphere (l d) d, 0 ≤ v w := by
    intro w hw
    have hh := Complex.abs_im_le_norm (w-l d)
    rw [← dist_eq_norm, mem_sphere.mp hw, Complex.sub_im] at hh
    change |w.im - -d| ≤ d at hh
    have him : w.im ≤ 0 := by linarith [(abs_le.mp hh).2]
    have hball := Bsub (sphere_subset_closedBall hw)
    rcases him.lt_or_eq with h | h
    · exact neg_nonneg.mpr (hs _ hball h).le
    · simp [v,hb _ hball h]
  have hpos : 0 < v (l d) := neg_pos.mpr (hs _ (Bsub (mem_closedBall_self hd.le)) (by change -d < 0; linarith))
  have hlow {y : ℝ} (hy : 0 < y) (hdy : y < d) : y * (v (l d)/(2*d)) ≤ v (l y) := by
    have he : dist (l y) (l d) = d-y := by rw [hdist, abs_of_neg (sub_neg.mpr hdy)]; ring
    have HH := harmonic_disk_lower hd hv hn (z := l y) (mem_ball.mpr (by rw [he]; linarith))
    rw [he] at HH
    apply le_trans _ HH
    rw [show d - (d-y) = y by ring, ← mul_div_assoc, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_left (mul_nonneg hy.le hpos.le) (by linarith) (by linarith)
  let ε := v (l d)/(4*d)
  have hε : 0 < ε := div_pos hpos (by positivity)
  intro hzero
  have H := (hG _ (mem_ball_self hR)).differentiableAt.hasDerivAt.isLittleO.bound hε
  rw [hzero] at H
  have hl : Continuous l := Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id.neg)
  have hl₀ : Tendsto l (𝓝 0) (𝓝 (a : ℂ)) := h0 ▸ hl.continuousAt.tendsto
  have hnear : ∀ᶠ y in 𝓝[>] (0 : ℝ), ‖G (l y) - G a - (l y - a) • (0 : ℂ)‖ ≤ ε * ‖l y - a‖ :=
    mem_nhdsWithin_of_mem_nhds (hl₀ H)
  have hposY : ∀ᶠ y in 𝓝[>] (0:ℝ), 0 < y := self_mem_nhdsWithin
  have hsmallY : ∀ᶠ y in 𝓝[>] (0:ℝ), y < d := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)
  obtain ⟨y,hy0,hyd,hy⟩ := (hposY.and (hsmallY.and hnear)).exists
  have he : ‖l y - (a : ℂ)‖ = y := by rw [← dist_eq_norm, ← h0, hdist]; simp [abs_of_pos hy0]
  have hupper : ‖G (l y)-G a‖ ≤ ε*y := by simpa [he] using hy
  have hlo := hlow hy0 hyd
  have hmid := neg_abs_le (G (l y)-G a).im
  have hb₀ := hb _ (mem_ball_self hR) (by simp)
  have him := Complex.abs_im_le_norm (G (l y)-G a)
  rw [Complex.sub_im, hb₀, sub_zero] at him hmid
  change y*(v (l d)/(2*d)) ≤ -(G (l y)).im at hlo
  have hε' : v (l d)/(2*d) = 2*ε := by dsimp [ε]; field_simp; ring
  rw [hε'] at hlo
  nlinarith [mul_pos (show 0 < y from hy0) hε]

end Muskat.Proof
