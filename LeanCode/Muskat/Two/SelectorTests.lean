module

public import Muskat.Two.WedgeTest

@[expose] public section

/-! Compact moment tests for a moving two-ray corner. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def selectorTest (φ : ℝ → ℝ) := deriv (deriv φ)

def flankBump : ContDiffBump ((3:ℝ)/2) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def vertexBump : ContDiffBump (0:ℝ) := ⟨1/8,1/4,by norm_num,by norm_num⟩

def flankTest := selectorTest flankBump

def vertexTest := selectorTest vertexBump

theorem bump_univ {c : ℝ} (φ : ContDiffBump c) : IsTestOn univ (φ : ℝ → ℝ) :=
  ⟨φ.contDiff,φ.hasCompactSupport,subset_univ _⟩

theorem selectorTest_isTest {U : Set ℝ} {φ : ℝ → ℝ} (h : IsTestOn U φ) :
    IsTestOn U (selectorTest φ) := by
  have H := deriv_test (deriv_test (testOn_mono h (subset_univ _)))
  exact ⟨H.1,H.2.1,tsupport_deriv_subset.trans (tsupport_deriv_subset.trans h.2.2)⟩

theorem flankTest_spec : IsTestOn (Ioo 1 2) flankTest := by
  refine selectorTest_isTest ⟨flankBump.contDiff,flankBump.hasCompactSupport,?_⟩
  intro x hx
  rw [flankBump.tsupport_eq,mem_closedBall,Real.dist_eq,abs_le] at hx
  change -(1/4:ℝ) ≤ x-3/2 ∧ x-3/2 ≤ 1/4 at hx
  constructor <;> linarith [hx.1,hx.2]

theorem vertexTest_spec : IsTestOn (Ioo (-(1/2)) (1/2)) vertexTest := by
  refine selectorTest_isTest ⟨vertexBump.contDiff,vertexBump.hasCompactSupport,?_⟩
  intro x hx
  rw [vertexBump.tsupport_eq,mem_closedBall_zero_iff,Real.norm_eq_abs,abs_le] at hx
  change -(1/4:ℝ) ≤ x ∧ x ≤ 1/4 at hx
  constructor <;> linarith [hx.1,hx.2]

theorem selectorTest_affine {φ : ℝ → ℝ} (hφ : IsTestOn univ φ) (a b : ℝ) :
    (∫ x, selectorTest φ x*(a+b*x)) = 0 := by
  let η := selectorTest φ
  have hφ' := deriv_test hφ
  have hη := selectorTest_isTest hφ
  have hi : Integrable η := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  have hx : Integrable (fun x : ℝ => η x*x) := (hη.1.continuous.mul continuous_id).integrable_of_hasCompactSupport hη.2.1.mul_right
  have h₁ : ∫ x, η x = 0 := (integral_test_affine hφ').1
  have h₂ : (∫ x : ℝ, η x*x) = 0 := by rw [show (∫ x, η x*x) = _ from (integral_test_affine hφ').2,
    (integral_test_affine hφ).1,neg_zero]
  have he (x : ℝ) : η x*(a+b*x) = η x*a + b*(η x*x) := by ring
  change (∫ x, η x*(a+b*x)) = 0
  simp only [he,integral_add (hi.mul_const _) (hx.const_mul _),integral_const_mul,integral_mul_const,
    h₁,h₂,zero_mul,mul_zero,add_zero]

/-- At the vertex the symmetric test measures the slope jump exactly. -/
theorem vertexTest_wedge (p q : ℝ) : (∫ x, vertexTest x*wedge p q x) = q-p := by
  let φ : ℝ → ℝ := vertexBump
  let ξ := deriv φ
  let η := vertexTest
  have cφ := bump_univ vertexBump
  have cξ := deriv_test cφ
  have cη := deriv_test cξ
  have hξ (x : ℝ) : HasDerivAt ξ (η x) x := (cξ.1.differentiable (by simp) x).hasDerivAt
  have hφ (x : ℝ) : HasDerivAt φ (ξ x) x := (cφ.1.differentiable (by simp) x).hasDerivAt
  let P (x : ℝ) := x*ξ x-φ x
  have hD (x : ℝ) : HasDerivAt P (η x*x) x := by
    have H := (((hasDerivAt_id x).mul (hξ x)).sub (hφ x))
    convert H using 1 <;> first | rfl | dsimp; ring
  have hηI : Integrable (fun x : ℝ => η x*x) := (cη.1.continuous.mul continuous_id).integrable_of_hasCompactSupport cη.2.1.mul_right
  have hp0 : P 0 = -1 := by simp [P,φ,vertexBump.one_of_mem_closedBall (mem_closedBall_self vertexBump.rIn_pos.le)]
  have hP : Tendsto P atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [Ioi_mem_atTop (1:ℝ)] with x hx
    have hn : x ∉ tsupport φ := by
      rw [show tsupport φ = closedBall 0 (1/4:ℝ) from vertexBump.tsupport_eq,mem_closedBall_zero_iff,Real.norm_eq_abs]
      linarith [le_abs_self x,show 1<x from hx]
    have h₁ := image_eq_zero_of_notMem_tsupport hn
    have h₂ := image_eq_zero_of_notMem_tsupport (fun h => hn (tsupport_deriv_subset h))
    simp [P,ξ,h₁,h₂]
  have hhalf := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => hD x) hηI.integrableOn hP
  rw [hp0,zero_sub,neg_neg] at hhalf
  have hfull : (∫ x : ℝ, η x*x) = 0 := by simpa [η,vertexTest] using selectorTest_affine cφ (0:ℝ) 1
  let Z := (Ioi (0:ℝ)).indicator (fun x : ℝ => η x*x)
  have heq (x : ℝ) : η x*wedge p q x = p*(η x*x)+(q-p)*Z x := by
    rcases lt_trichotomy x 0 with hx | rfl | hx
    · simp [wedge,Z,hx,hx.not_gt]; ring
    · simp [wedge,Z]
    · simp [wedge,Z,hx,hx.not_gt]; ring
  have ih : Integrable Z := hηI.indicator measurableSet_Ioi
  have hZI : (∫ x, Z x) = 1 := by rw [show (∫ x, Z x) = _ from integral_indicator measurableSet_Ioi]; exact hhalf
  change (∫ x, η x*wedge p q x) = q-p
  simp only [heq,integral_add (hηI.const_mul p) (ih.const_mul _),integral_const_mul,hZI,hfull,mul_one,mul_zero,zero_add]

end Muskat.Two
