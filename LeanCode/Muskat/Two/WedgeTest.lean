module

public import Muskat.Two.WedgeSector
public import Muskat.Two.FrameLaw

@[expose] public section

/-! A compact smooth test detecting the non-affine flank of the wedge stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

theorem integral_by_parts_test {φ U V : ℝ → ℝ} (hφ : IsTestOn univ φ)
    (hu : Continuous U) (hv : Continuous V) (hd : ∀ x ∈ tsupport φ, HasDerivAt U (V x) x) :
    (∫ x, deriv φ x*U x) = -(∫ x, φ x*V x) := by
  have hh := deriv_test hφ
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable hd (fun x _ => (hφ.1.differentiable (by simp) x).hasDerivAt)
    ((hu.mul hh.1.continuous).integrable_of_hasCompactSupport hh.2.1.mul_left)
    ((hv.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    ((hu.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
  simpa only [mul_comm (U _) _,mul_comm (V _) _] using h

/-- A nonzero compact test annihilates every affine function on the right
flank but pairs nontrivially with the explicit wedge flux derivative. -/
theorem wedgeFlux_test {p q c : ℝ} (hpq : p ≠ q) (hc : c ≠ 0) :
    ∃ η : ℝ → ℝ, IsTestOn (Ioo 1 2) η ∧
      (∀ a b : ℝ, (∫ x, η x*(a+b*x)) = 0) ∧
      (∫ x, deriv η x * nonlinearTrace c (wedge p q) x) ≠ 0 := by
  let ψ : ContDiffBump ((3:ℝ)/2) := ⟨1/8,1/4,by norm_num,by norm_num⟩
  let φ := (ψ : ℝ → ℝ)
  let η := deriv (deriv φ)
  have hφ : IsTestOn univ φ := ⟨ψ.contDiff,ψ.hasCompactSupport,subset_univ _⟩
  have hs : tsupport φ ⊆ Ioo (1:ℝ) 2 := by
    intro x hx
    rw [show tsupport φ = Metric.closedBall (3/2) (1/4) from ψ.tsupport_eq,
      Metric.mem_closedBall,Real.dist_eq,abs_le] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hφ' := deriv_test hφ
  have hη : IsTestOn univ η := deriv_test hφ'
  have hs' : tsupport (deriv φ) ⊆ Ioo (1:ℝ) 2 := tsupport_deriv_subset.trans hs
  have hsη : tsupport η ⊆ Ioo (1:ℝ) 2 := tsupport_deriv_subset.trans hs'
  refine ⟨η,⟨hη.1,hη.2.1,hsη⟩,?_,?_⟩
  · intro a b
    have hi := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
    have hηx : Integrable (fun x : ℝ => η x*x) :=
      (hη.1.continuous.mul continuous_id).integrable_of_hasCompactSupport hη.2.1.mul_right
    have h₁ : ∫ x, η x = 0 := (integral_test_affine hφ').1
    have h₂ : (∫ x : ℝ, η x*x) = 0 := by rw [show (∫ x, η x*x) = _ from (integral_test_affine hφ').2,
      (integral_test_affine hφ).1,neg_zero]
    have he (x : ℝ) : η x*(a+b*x) = η x*a + b*(η x*x) := by ring
    simp only [he,integral_add (hi.mul_const _) (hηx.const_mul _),integral_const_mul,integral_mul_const,
      h₁,h₂,zero_mul,mul_zero,add_zero]
  · let A := renormalizedStream c (wedge p q) ⟨1,q⟩
    let B := c*((q-p)/(1+p^2))
    have hB : B ≠ 0 := mul_ne_zero hc (div_ne_zero (sub_ne_zero.mpr hpq.symm) (by positivity))
    let l (x : ℝ) := max (1/2 : ℝ) x
    have hl : Continuous l := continuous_const.max continuous_id
    have hp (x : ℝ) : 0 < l x := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) (le_max_left ..)
    have hloc {x : ℝ} (hx : 1 < x) : l =ᶠ[𝓝 x] id :=
      (eventually_gt_nhds (by linarith : 1/2 < x)).mono fun _ h => max_eq_right h.le
    let H₀ (x : ℝ) := x*A - B*x*Real.log (l x)
    let H₁ (x : ℝ) := A - B*(Real.log (l x)+1)
    let H₂ (x : ℝ) := -B/(l x)
    let H₃ (x : ℝ) := B/(l x)^2
    have hc₀ : Continuous H₀ := (continuous_id.mul continuous_const).sub
      ((continuous_const.mul continuous_id).mul (hl.log fun x => (hp x).ne'))
    have hc₁ : Continuous H₁ := continuous_const.sub
      (continuous_const.mul ((hl.log fun x => (hp x).ne').add continuous_const))
    have hc₂ : Continuous H₂ := continuous_const.div hl (fun x => (hp x).ne')
    have hc₃ : Continuous H₃ := continuous_const.div (hl.pow 2) (fun x => pow_ne_zero _ (hp x).ne')
    have d₀ (x : ℝ) (hx : 1 < x) : HasDerivAt H₀ (H₁ x) x := by
      have hh := (hasDerivAt_id x).congr_of_eventuallyEq (hloc hx)
      have hd := ((hasDerivAt_id x).mul_const A).sub (((hasDerivAt_id x).const_mul B).mul (hh.log (hp x).ne'))
      apply hd.congr_deriv
      have h := (hloc hx).eq_of_nhds
      simp only [id] at h ⊢
      dsimp only [H₁]
      rw [h]; field_simp [show x ≠ 0 by linarith]
    have d₁ (x : ℝ) (hx : 1 < x) : HasDerivAt H₁ (H₂ x) x := by
      have hh := (hasDerivAt_id x).congr_of_eventuallyEq (hloc hx)
      apply ((((hh.log (hp x).ne').add_const 1).const_mul B).const_sub A).congr_deriv
      dsimp only [H₂]; ring
    have d₂ (x : ℝ) (hx : 1 < x) : HasDerivAt H₂ (H₃ x) x := by
      have hh := (hasDerivAt_id x).congr_of_eventuallyEq (hloc hx)
      have ht := ((hasDerivAt_const x (-B)).div hh (hp x).ne')
      apply ht.congr_deriv
      dsimp only [H₃]; ring
    have heq : (∫ x, deriv η x*nonlinearTrace c (wedge p q) x) = ∫ x, deriv η x*H₀ x := by
      congr 1
      funext x
      by_cases h : deriv η x = 0
      · simp [h]
      · have h₁ := (hsη (tsupport_deriv_subset (subset_tsupport _ h))).1
        change deriv η x*renormalizedStream c (wedge p q) ⟨x,wedge p q x⟩ = _
        rw [wedge_right_trace _ _ _ _ h₁.le]
        simp only [H₀,A,B,(hloc h₁).eq_of_nhds,id]
    rw [heq,integral_by_parts_test hη hc₀ hc₁ (fun x hx => d₀ x (hsη hx).1),
      show (∫ x, η x*H₁ x) = _ from integral_by_parts_test hφ' hc₁ hc₂ (fun x hx => d₁ x (hs' hx).1),
      integral_by_parts_test hφ hc₂ hc₃ (fun x hx => d₂ x (hs hx).1),neg_neg]
    let T (x : ℝ) := φ x/(l x)^2
    have hT : Continuous T := hφ.1.continuous.div (hl.pow _) (fun x => pow_ne_zero _ (hp x).ne')
    have hTK : HasCompactSupport T := by
      dsimp only [T]
      simp only [div_eq_mul_inv]
      exact hφ.2.1.mul_right
    have hTi : Integrable T := hT.integrable_of_hasCompactSupport hTK
    have hpos : 0 < ∫ x, T x := by
      apply integral_pos_of_integrable_nonneg_nonzero hT hTi (fun x => div_nonneg ψ.nonneg (sq_nonneg _))
      have hψ : φ (3/2) = 1 := ψ.one_of_mem_closedBall (Metric.mem_closedBall_self ψ.rIn_pos.le)
      exact div_ne_zero (hψ.trans_ne one_ne_zero) (pow_ne_zero _ (hp _).ne')
    have he (x) : φ x*H₃ x = B*T x := by dsimp [H₃,T]; ring
    simp only [he,integral_const_mul,neg_ne_zero]
    exact mul_ne_zero hB hpos.ne'

end Muskat.Two
