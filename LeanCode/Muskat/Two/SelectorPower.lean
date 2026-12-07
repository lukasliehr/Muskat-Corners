module

public import Muskat.Two.SelectorTests

@[expose] public section

/-! A fixed moment of a non-affine homogeneous flank has a uniform sign under small translations. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def selectorSign (negative : Bool) : ℝ := if negative then -1 else 1

@[simp] theorem abs_selectorSign (b : Bool) : |selectorSign b| = 1 := by cases b <;> norm_num [selectorSign]

def shiftedPower (v k x : ℝ) := (max (1/4:ℝ) (x+v))^k

theorem shiftedPower_continuous (v k : ℝ) : Continuous (shiftedPower v k) := by
  apply Continuous.rpow_const (continuous_const.max (continuous_id.add continuous_const))
  intro x; exact Or.inl ((lt_of_lt_of_le (by norm_num : (0:ℝ)<1/4) (le_max_left ..)).ne')

theorem shiftedPower_eq {v x : ℝ} (hv : |v| ≤ 1/4) (hx : 1 < x) (k : ℝ) :
    shiftedPower v k x = (x+v)^k := by
  rw [shiftedPower,max_eq_right (by linarith [(abs_le.mp hv).1])]

theorem shifted_ibp {φ : ℝ → ℝ} (hφ : IsTestOn (Ioo 1 2) φ) {v : ℝ} (hv : |v| ≤ 1/4) (k : ℝ) :
    (∫ x, deriv φ x*shiftedPower v k x) = -k*(∫ x, φ x*shiftedPower v (k-1) x) := by
  let G (x : ℝ) := k*shiftedPower v (k-1) x
  have HC : Continuous G := continuous_const.mul (shiftedPower_continuous ..)
  have D (x : ℝ) (hx : x ∈ tsupport φ) : HasDerivAt (shiftedPower v k) (G x) x := by
    have hh := (hφ.2.2 hx).1
    have hpos : 0 < x+v := by linarith [(abs_le.mp hv).1]
    have he : shiftedPower v k =ᶠ[𝓝 x] fun y => (y+v)^k :=
      (eventually_gt_nhds hh).mono (fun y hy => shiftedPower_eq hv hy _)
    have H := (((hasDerivAt_id x).add_const v).rpow_const (p := k) (Or.inl hpos.ne')).congr_of_eventuallyEq he
    simpa [G,shiftedPower_eq hv hh] using H
  rw [integral_by_parts_test (testOn_mono hφ (subset_univ _)) (shiftedPower_continuous ..) HC D]
  simp_rw [show ∀ x, φ x*G x = k*(φ x*shiftedPower v (k-1) x) from fun x => by dsimp [G]; ring,integral_const_mul,neg_mul]

/-- At every exponent in (0,2) apart from one, one of the two signs works
simultaneously for all shifts of absolute value at most one quarter. -/
theorem signed_flank_power {k A : ℝ} (hk : k ∈ Ioo (0:ℝ) 2) (hk₁ : k ≠ 1) (hA : A ≠ 0) :
    ∃ b : Bool, ∃ c > 0, ∀ v : ℝ, |v| ≤ 1/4 →
      c ≤ selectorSign b*(∫ x, deriv flankTest x*(A*(x+v)^k)) := by
  let L := -A*k*(k-1)*(k-2)
  have hL : L ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hA) hk.1.ne')
    (sub_ne_zero.mpr hk₁)) (sub_ne_zero.mpr hk.2.ne)
  let b := decide (L < 0)
  have hsg : selectorSign b*L = |L| := by
    by_cases h : L < 0
    · simp [selectorSign,b,h,abs_of_neg h]
    · simp [selectorSign,b,h,abs_of_nonneg (le_of_not_gt h)]
  let φ : ℝ → ℝ := flankBump
  have hφ : IsTestOn (Ioo 1 2) φ := by
    refine ⟨flankBump.contDiff,flankBump.hasCompactSupport,?_⟩
    intro x hx
    rw [show tsupport φ = closedBall (3/2) (1/4) from flankBump.tsupport_eq,mem_closedBall,Real.dist_eq,abs_le] at hx
    constructor <;> linarith [hx.1,hx.2]
  have hφ' : IsTestOn (Ioo 1 2) (deriv φ) :=
    ⟨(deriv_test (bump_univ flankBump)).1,(deriv_test (bump_univ flankBump)).2.1,tsupport_deriv_subset.trans hφ.2.2⟩
  let m := (3:ℝ)^(k-3)
  have hm : 0 < m := Real.rpow_pos_of_pos (by norm_num) _
  have iφ : Integrable φ := hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1
  have iφpos : 0 < ∫ x, φ x := integral_pos_of_integrable_nonneg_nonzero hφ.1.continuous iφ
    (fun _ => flankBump.nonneg) (x := 3/2) (show φ (3/2) ≠ 0 from
      (flankBump.one_of_mem_closedBall (mem_closedBall_self flankBump.rIn_pos.le)).trans_ne one_ne_zero)
  refine ⟨b, |L| *(m*∫ x, φ x),mul_pos (abs_pos.mpr hL) (mul_pos hm iφpos),?_⟩
  intro v hv
  have H := shifted_ibp flankTest_spec hv k
  have H₁ := shifted_ibp hφ' hv (k-1)
  have H₂ := shifted_ibp hφ hv (k-2)
  change (∫ x, flankTest x * _) = _ at H₁
  rw [show k-1-1=k-2 by ring] at H₁
  rw [show k-2-1=k-3 by ring] at H₂
  rw [H₁,H₂] at H
  have he (x : ℝ) : deriv flankTest x*(A*(x+v)^k) = A*(deriv flankTest x*shiftedPower v k x) := by
    by_cases hx : deriv flankTest x = 0
    · simp [hx]
    · have h := (flankTest_spec.2.2 (tsupport_deriv_subset (subset_tsupport _ hx))).1
      rw [shiftedPower_eq hv h]; ring
  simp_rw [he,integral_const_mul,H]
  have hlo : m*(∫ x, φ x) ≤ ∫ x, φ x*shiftedPower v (k-3) x := by
    rw [←integral_const_mul]
    apply integral_mono (iφ.const_mul _) ((hφ.1.continuous.mul (shiftedPower_continuous ..)).integrable_of_hasCompactSupport hφ.2.1.mul_right)
    intro x
    by_cases hx : φ x = 0
    · simp [hx]
    have hxx := hφ.2.2 (subset_tsupport _ hx)
    change m*φ x ≤ φ x*shiftedPower v (k-3) x
    rw [shiftedPower_eq hv hxx.1,mul_comm m]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos (by linarith [hxx.1,(abs_le.mp hv).1])
      (by linarith [hxx.2,(abs_le.mp hv).2] : x+v ≤ 3) (by linarith [hk.2])) flankBump.nonneg
  apply (mul_le_mul_of_nonneg_left hlo (abs_nonneg L)).trans_eq
  rw [←hsg]
  dsimp only [L]; ring

end Muskat.Two
