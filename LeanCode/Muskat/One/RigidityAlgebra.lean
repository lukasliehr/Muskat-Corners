module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! # Terminal slope algebra and recovery of actual derivatives -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ContDiff Topology

namespace Muskat.Proof

/-- The swapped negative reciprocal slopes have supplementary opening and the
same bisector at every acute or right-angle graph corner. -/
theorem terminal_angles {mL mR : ℝ} (h : opening mL mR ≤ Real.pi/2) :
    0 < mL ∧ mR < 0 ∧
      opening (-1/mR) (-1/mL) = Real.pi - opening mL mR ∧
      bisector (-1/mR) (-1/mL) = bisector mL mR := by
  change Real.pi + Real.arctan mR - Real.arctan mL ≤ _ at h
  have hl : 0 < mL := Real.arctan_pos.mp (by linarith [Real.neg_pi_div_two_lt_arctan mR])
  have hr : mR < 0 := Real.arctan_lt_zero.mp (by linarith [Real.arctan_lt_pi_div_two mL])
  refine ⟨hl,hr,?_,?_⟩ <;>
    simp only [bisector,opening,neg_div,one_div,Real.arctan_neg,
      Real.arctan_inv_of_pos hl,Real.arctan_inv_of_neg hr] <;> ring

/-- A common curvature bound and convergence of the heights to an affine function
force convergence of the actual first derivatives at the center. Only pointwise
height convergence is needed on the interval. -/
theorem slope_recovery {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {a M b m : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hs : ∀ i, ContDiffOn ℝ 2 (f i) (Ioo (-a) a))
    (hc : ∀ i x, x ∈ Ioo (-a) a → |deriv (deriv (f i)) x| ≤ M)
    (ht : ∀ x ∈ Ioo (-a) a, Tendsto (fun i => f i x) l (𝓝 (b+m*x))) :
    Tendsto (fun i => deriv (f i) 0) l (𝓝 m) := by
  have h₀ : (0 : ℝ) ∈ Ioo (-a) a := ⟨by linarith,ha⟩
  have hdiff (i) (x : ℝ) (hx : x ∈ Ioo (-a) a) : ContDiffAt ℝ 2 (f i) x :=
    (hs i x hx).contDiffAt (isOpen_Ioo.mem_nhds hx)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let r := min (a/2) (ε/(4*(M+1)))
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  have hra : r < a := (min_le_left _ _).trans_lt (by linarith)
  have hmr : M*r ≤ ε/2 := by
    have H := (le_div_iff₀ (by positivity : 0 < 4*(M+1))).mp (min_le_right (a/2) (ε/(4*(M+1))))
    change r * (4*(M+1)) ≤ ε at H
    nlinarith [mul_nonneg hM hr.le]
  have hI : Icc (0:ℝ) r ⊆ Ioo (-a) a := fun x hx => ⟨h₀.1.trans_le hx.1,hx.2.trans_lt hra⟩
  have hsec : Tendsto (fun i => (f i r - f i 0)/r) l (𝓝 m) := by
    have H := ((ht r ⟨by linarith,hra⟩).sub (ht 0 h₀)).div_const r
    simpa [hr.ne'] using H
  filter_upwards [Metric.tendsto_nhds.mp hsec (ε/2) (by positivity)] with i hi
  have hd (x : ℝ) (hx : x ∈ Icc 0 r) := hdiff i x (hI hx)
  have h₂ (x : ℝ) (hx : x ∈ Icc 0 r) : ContDiffAt ℝ 1 (deriv (f i)) x :=
    ContDiffAt.derivWithin (hd x hx) (by decide)
  obtain ⟨y,hy,hy'⟩ := exists_deriv_eq_slope (f := f i) hr
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => ((hd x (Ioo_subset_Icc_self hx)).differentiableAt (by decide)).differentiableWithinAt)
  have hiy : Icc (0:ℝ) y ⊆ Icc 0 r := Icc_subset_Icc_right hy.2.le
  obtain ⟨z,hz,hz'⟩ := exists_deriv_eq_slope (f := deriv (f i)) hy.1
    (fun x hx => (h₂ x (hiy hx)).continuousAt.continuousWithinAt)
    (fun x hx => ((h₂ x (hiy (Ioo_subset_Icc_self hx))).differentiableAt (by decide)).differentiableWithinAt)
  rw [sub_zero] at hy' hz'
  have h := hc i z (hI (hiy (Ioo_subset_Icc_self hz)))
  rw [hz',abs_div,abs_of_pos hy.1] at h
  have he := (div_le_iff₀ hy.1).mp h
  have hr' := mul_le_mul_of_nonneg_left hy.2.le hM
  rw [Real.dist_eq]
  change dist ((f i r - f i 0)/r) m < ε/2 at hi
  rw [← hy',Real.dist_eq] at hi
  exact (abs_sub_le (deriv (f i) 0) (deriv (f i) y) m).trans_lt (by rw [abs_sub_comm (deriv (f i) 0)]; linarith)

end Muskat.Proof
