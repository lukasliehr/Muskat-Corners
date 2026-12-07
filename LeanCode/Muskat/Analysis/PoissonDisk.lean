module

public import Mathlib

import all Mathlib.Analysis.Complex.Poisson

@[expose] public section

/-! # Harmonic Dirichlet extension from a circle -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory Metric Complex InnerProductSpace Real
open scoped Topology ContDiff ComplexConjugate NNReal ENNReal

namespace Muskat.Proof

/-- Average with the Poisson kernel, at an interior point of the disk. -/
def poissonIntegral (c : ℂ) (R : ℝ) (k : ℂ → ℝ) (w : ℂ) : ℝ :=
  circleAverage (fun z => poissonKernel c w z * k z) c R

def cauchyData (c : ℂ) (R : ℝ) (k : ℂ → ℝ) (w : ℂ) : ℂ :=
  (2 * π * I : ℂ)⁻¹ • ∮ z in C(c,R), (z - w)⁻¹ • (k z : ℂ)

theorem cauchyData_analytic {c w : ℂ} {R : ℝ} (hR : 0 < R)
    {k : ℂ → ℝ} (hk : ContinuousOn k (sphere c R)) (hw : w ∈ ball c R) :
    AnalyticAt ℂ (cauchyData c R k) w := by
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have H := hasFPowerSeriesOn_cauchy_integral (c := c) (R := r)
    (f := fun z => (k z : ℂ)) ((continuous_ofReal.comp_continuousOn hk).circleIntegrable hR.le)
    (show 0 < r from hR)
  apply H.analyticAt_of_mem
  change edist w c < (r : ℝ≥0∞)
  exact_mod_cast (show nndist w c < r from (show dist w c < R from hw))

theorem poissonIntegral_eq_re {c w : ℂ} {R : ℝ} (hR : 0 < R)
    {k : ℂ → ℝ} (hk : ContinuousOn k (sphere c R)) (hw : w ∈ ball c R) :
    poissonIntegral c R k w =
      (2 * cauchyData c R k w - circleAverage (fun z => (k z : ℂ)) c R).re := by
  let f : ℂ → ℂ := fun z => (k z : ℂ)
  let B : ℂ → ℂ := fun z => (z - c) / (z - w) * f z
  have hwz {z : ℂ} (hz : z ∈ sphere c R) : z - w ≠ 0 := by
    intro he
    have := sub_eq_zero.mp he
    subst z
    exact (ne_of_lt (mem_ball.mp hw)) (mem_sphere.mp hz)
  have hc : ContinuousOn f (sphere c R) := continuous_ofReal.comp_continuousOn hk
  have hB : ContinuousOn B (sphere c R) :=
    ((continuous_id.sub continuous_const).continuousOn.div
       (continuous_id.sub continuous_const).continuousOn (fun _ hz => hwz hz)).mul hc
  have hBi := hB.circleIntegrable hR.le
  have hfi := hc.circleIntegrable hR.le
  have hA : circleAverage B c R = cauchyData c R k w := by
    rw [circleAverage_eq_circleIntegral hR.ne']
    unfold cauchyData
    congr 1
    apply circleIntegral.integral_congr hR.le
    intro z hz
    have hzc : z - c ≠ 0 := by
      intro he
      simp [sub_eq_zero.mp he] at hz
      exact hR.ne hz
    change (z - c)⁻¹ * ((z - c) / (z - w) * (k z : ℂ)) = (z - w)⁻¹ * _
    field_simp [hzc, hwz hz]
  calc
    _ = circleAverage (reCLM ∘ (fun z => B z + B z - f z)) c R := by
      apply circleAverage_congr_sphere
      intro z hz
      have hzw := hwz (by simpa [abs_of_pos hR] using hz)
      have he : B z + B z - f z = herglotzRieszKernel c w z * f z := by
        dsimp [B]
        rw [herglotzRieszKernel_def]
        have heq : z - c - (w - c) = z - w := by ring
        rw [heq]
        field_simp [hzw]
        ring
      change poissonKernel c w z * k z = (B z + B z - f z).re
      rw [he, poissonKernel_eq_re_herglotzRieszKernel]
      simp [f]
    _ = _ := by
      change circleAverage (reCLM ∘ (B + B - f)) c R = _
      rw [reCLM.circleAverage_comp_comm ((hBi.add hBi).sub hfi)]
      change (circleAverage (B + B - f) c R).re = _
      rw [circleAverage_sub (hBi.add hBi) hfi, circleAverage_add hBi hBi, hA, two_mul]

theorem poissonIntegral_harmonic {c : ℂ} {R : ℝ} (hR : 0 < R)
    {k : ℂ → ℝ} (hk : ContinuousOn k (sphere c R)) :
    HarmonicOnNhd (poissonIntegral c R k) (ball c R) := by
  intro w hw
  have ha := cauchyData_analytic hR hk hw
  let f : ℂ → ℂ := fun z => 2 * cauchyData c R k z - circleAverage (fun v => (k v : ℂ)) c R
  have H : AnalyticAt ℂ f w := (analyticAt_const.mul ha).sub analyticAt_const
  have he : poissonIntegral c R k =ᶠ[𝓝 w] (fun z => (f z).re) :=
    Filter.eventually_of_mem (isOpen_ball.mem_nhds hw) fun _ hz => poissonIntegral_eq_re hR hk hz
  exact (harmonicAt_congr_nhds he).mpr H.harmonicAt_re

theorem continuousOn_poissonKernel {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) :
    ContinuousOn (poissonKernel c w) (sphere c R) := by
  unfold poissonKernel
  refine ((continuous_id.sub continuous_const).norm.pow 2 |>.sub continuous_const).continuousOn.div
    (by fun_prop) ?_
  intro z hz
  have hzw : z ≠ w := fun he => (ne_of_lt (mem_ball.mp hw)) (he ▸ mem_sphere.mp hz)
  have he : z - c - (w - c) = z - w := by abel
  simp [he, sub_ne_zero.mpr hzw]

theorem poisson_on_sphere_nonneg {c w z : ℂ} {R : ℝ} (hw : w ∈ ball c R)
    (hz : z ∈ sphere c R) : 0 ≤ poissonKernel c w z := by
  unfold poissonKernel
  have h₁ : ‖z-c‖ = R := by simpa only [dist_eq_norm] using mem_sphere.mp hz
  have h₂ : ‖w-c‖ < R := by simpa only [dist_eq_norm] using mem_ball.mp hw
  exact div_nonneg (sub_nonneg.mpr (sq_le_sq' (by linarith [norm_nonneg (w-c)]) (by linarith)))
    (sq_nonneg _)

theorem poissonIntegral_mono {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R) {k l : ℂ → ℝ}
    (hk : ContinuousOn k (sphere c R)) (hl : ContinuousOn l (sphere c R))
    (hkl : ∀ z ∈ sphere c R, k z ≤ l z) :
    poissonIntegral c R k w ≤ poissonIntegral c R l w := by
  have hR := (dist_nonneg (α := ℂ) (x := w) (y := c)).trans (mem_ball.mp hw).le
  apply circleAverage_mono (((continuousOn_poissonKernel hw).mul hk).circleIntegrable hR)
    (((continuousOn_poissonKernel hw).mul hl).circleIntegrable hR)
  intro z hz
  rw [abs_of_nonneg hR] at hz
  exact mul_le_mul_of_nonneg_left (hkl _ hz) (poisson_on_sphere_nonneg hw hz)

theorem poissonIntegral_reproduces {c w : ℂ} {R : ℝ} (hw : w ∈ ball c R)
    {k : ℂ → ℝ} (hk : HarmonicOnNhd k (closedBall c R)) :
    poissonIntegral c R k w = k w := hk.circleAverage_poissonKernel_smul hw

/-- The extension takes its prescribed values on the entire boundary. -/
def poissonExtension (c : ℂ) (R : ℝ) (k : ℂ → ℝ) (z : ℂ) : ℝ :=
  if z ∈ ball c R then poissonIntegral c R k z else k z

theorem poissonExtension_eqOn {c : ℂ} {R : ℝ} (k : ℂ → ℝ) :
    EqOn (poissonExtension c R k) k (sphere c R) := by
  intro z hz
  simp [poissonExtension, mem_ball, mem_sphere.mp hz]

theorem poissonExtension_harmonic {c : ℂ} {R : ℝ} (hR : 0 < R)
    {k : ℂ → ℝ} (hk : ContinuousOn k (sphere c R)) :
    HarmonicOnNhd (poissonExtension c R k) (ball c R) := by
  intro w hw
  apply (harmonicAt_congr_nhds (f₂ := poissonIntegral c R k) _).mpr (poissonIntegral_harmonic hR hk w hw)
  filter_upwards [isOpen_ball.mem_nhds hw] with z hz
  simp [poissonExtension, hz]

theorem poissonExtension_bound {c w : ℂ} {R : ℝ} (hw : w ∈ closedBall c R)
    {k l u : ℂ → ℝ} (hk : ContinuousOn k (sphere c R))
    (hl : HarmonicOnNhd l (closedBall c R)) (hu : HarmonicOnNhd u (closedBall c R))
    (hb : ∀ z ∈ sphere c R, l z ≤ k z ∧ k z ≤ u z) :
    l w ≤ poissonExtension c R k w ∧ poissonExtension c R k w ≤ u w := by
  rcases (mem_closedBall.mp hw).lt_or_eq with hi | he
  · have hi' := mem_ball.mpr hi
    have hc₁ := hl.contDiffOn.continuousOn.mono sphere_subset_closedBall
    have hc₂ := hu.contDiffOn.continuousOn.mono sphere_subset_closedBall
    rw [poissonExtension, if_pos hi', ← poissonIntegral_reproduces hi' hl, ← poissonIntegral_reproduces hi' hu]
    exact ⟨poissonIntegral_mono hi' hc₁ hk (fun z hz => (hb z hz).1),
      poissonIntegral_mono hi' hk hc₂ (fun z hz => (hb z hz).2)⟩
  · have hz := mem_sphere.mpr he
    rw [poissonExtension_eqOn k hz]
    exact hb w hz

/-- On the boundary circle this affine harmonic function is the squared
distance from the marked point. -/
def circleBarrier (c ξ z : ℂ) : ℝ := 2 * ((ξ-z) * conj (ξ-c)).re

theorem circleBarrier_eq {c ξ z : ℂ} {R : ℝ}
    (hξ : ξ ∈ sphere c R) (hz : z ∈ sphere c R) :
    circleBarrier c ξ z = dist z ξ ^ 2 := by
  have he : Complex.normSq (z-c) = Complex.normSq (ξ-c) := by
    simp [Complex.normSq_eq_norm_sq, ← dist_eq_norm, mem_sphere.mp hξ, mem_sphere.mp hz]
  rw [dist_eq_norm, ← Complex.normSq_eq_norm_sq]
  simp [circleBarrier, Complex.normSq_apply, Complex.mul_re] at he ⊢
  nlinarith only [he]

theorem harmonic_circleBarrier (c ξ : ℂ) :
    HarmonicOnNhd (circleBarrier c ξ) univ := by
  intro z _
  have H : AnalyticAt ℂ (fun w : ℂ => 2 * ((ξ-w) * conj (ξ-c))) z := by fun_prop
  convert H.harmonicAt_re using 1
  funext w
  simp [circleBarrier, Complex.mul_re]

theorem continuousOn_poissonExtension {c : ℂ} {R : ℝ} (hR : 0 < R)
    {k : ℂ → ℝ} (hk : ContinuousOn k (sphere c R)) :
    ContinuousOn (poissonExtension c R k) (closedBall c R) := by
  intro ξ hξ
  rcases (mem_closedBall.mp hξ).lt_or_eq with hi | he
  · exact ((poissonExtension_harmonic hR hk _ (mem_ball.mpr hi)).1.continuousAt).continuousWithinAt
  have hξs := mem_sphere.mpr he
  rw [Metric.continuousWithinAt_iff, poissonExtension_eqOn k hξs]
  intro ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.mp (hk ξ hξs) (ε/2) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn
    (hk.sub (continuousOn_const (c := k ξ)))
  let C := (|M| + 1) / δ^2
  have hC : 0 < C := by dsimp [C]; positivity
  have hfit (z : ℂ) (hz : z ∈ sphere c R) :
      |k z - k ξ| ≤ ε/2 + C * circleBarrier c ξ z := by
    rw [circleBarrier_eq hξs hz]
    by_cases h : dist z ξ < δ
    · have hsmall := hclose hz h
      rw [Real.dist_eq] at hsmall
      linarith [mul_nonneg hC.le (sq_nonneg (dist z ξ))]
    · have hlarge : δ^2 ≤ dist z ξ ^ 2 :=
        sq_le_sq' (by linarith [dist_nonneg (x := z) (y := ξ)]) (le_of_not_gt h)
      have hprod : C * δ^2 = |M|+1 := by dsimp [C]; field_simp
      have hbound := hM z hz
      change ‖k z - k ξ‖ ≤ M at hbound
      rw [Real.norm_eq_abs] at hbound
      linarith [mul_le_mul_of_nonneg_left hlarge hC.le, le_abs_self M]
  let b := circleBarrier c ξ
  have hb : b ξ = 0 := by simp [b, circleBarrier]
  have hbc : Continuous b := by
    change Continuous (fun z : ℂ => 2 * ((ξ-z) * conj (ξ-c)).re)
    fun_prop
  have hnear := Metric.continuousAt_iff.mp ((continuous_const.mul hbc).continuousAt
    (x := ξ) : ContinuousAt (fun z => C * b z) ξ) (ε/2) (by linarith)
  obtain ⟨η, hη, hnear'⟩ := hnear
  refine ⟨η, hη, ?_⟩
  intro z hz hd
  have hcoeff : HarmonicOnNhd (fun w => C * b w) (closedBall c R) :=
    ((harmonic_circleBarrier c ξ).const_smul (c := C)).mono (subset_univ _)
  let l := fun w => k ξ - ε/2 - C*b w
  let u := fun w => k ξ + ε/2 + C*b w
  have hl : HarmonicOnNhd l (closedBall c R) := (harmonicOnNhd_const _).sub hcoeff
  have hu : HarmonicOnNhd u (closedBall c R) := (harmonicOnNhd_const _).add hcoeff
  have hs := poissonExtension_bound hz hk hl hu (fun x hx => by
    have hp := abs_le.mp (hfit x hx)
    dsimp [l,u,b]
    constructor <;> linarith)
  have hd' : dist (C * b z) (C * b ξ) < ε/2 := hnear' hd
  simp only [hb, mul_zero, Real.dist_eq, sub_zero] at hd'
  rw [Real.dist_eq, abs_lt]
  dsimp [l,u] at hs
  constructor <;> linarith [le_abs_self (C * b z)]

/-- The Dirichlet problem for continuous data on a positive-radius disk. -/
theorem poissonDirichletDisk {c : ℂ} {R : ℝ} (hR : 0 < R)
    {k : ℂ → ℝ} (hk : ContinuousOn k (sphere c R)) :
    ∃ h : ℂ → ℝ, ContinuousOn h (closedBall c R) ∧ HarmonicOnNhd h (ball c R) ∧
      EqOn h k (sphere c R) :=
  ⟨_, continuousOn_poissonExtension hR hk, poissonExtension_harmonic hR hk, poissonExtension_eqOn k⟩

end Muskat.Proof
