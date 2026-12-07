module

public import Muskat.One.TracePoisson
public import Muskat.Analysis.HalfDiskBarrier

@[expose] public section

/-! # Poisson recovery from the nearby trace and its weighted far tail -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem poisson_recovery {g : ℝ → ℝ} (hg : Continuous g) (hn : ∀ u, 0 ≤ g u)
    {s : ℝ} (hb : ∀ u, g u ≤ s) (hJ : Integrable (fun u => g u/u^2))
    {x y r M : ℝ} (hy : 0 < y) (hx : |x| ≤ r) (hr : 0 < r) (hM : 0 ≤ M)
    (hnear : ∀ u, |u| ≤ 2*r → g u ≤ M) :
    halfPoisson g ⟨x,-y⟩ ≤ M + (4*y/π)*traceMoment g := by
  let k (v : ℝ) := y/((v-x)^2+y^2)
  have hk : Integrable k := by
    have H := (integrable_inv_sq_add_sq hy).comp_add_right (-x)
    simpa only [k,sub_eq_add_neg,div_eq_mul_inv] using H.const_mul y
  have hk0 (v : ℝ) : 0 ≤ k v := div_nonneg hy.le (by positivity)
  have hi : Integrable (fun u => g u*k u) := by
    apply (hk.const_mul s).mono' (hg.measurable.mul (by dsimp [k]; fun_prop)).aestronglyMeasurable
    filter_upwards with u
    change ‖g u*k u‖ ≤ s*k u
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (hk0 _))]
    exact mul_le_mul_of_nonneg_right (hb u) (hk0 _)
  have hpt (v : ℝ) : g v*k v ≤ M*k v+4*y*(g v/v^2) := by
    by_cases h : |v| ≤ 2*r
    · exact (mul_le_mul_of_nonneg_right (hnear v h) (hk0 v)).trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (div_nonneg (hn v) (sq_nonneg _))))
    · have hpos : 0 < |v| := by linarith [lt_of_not_ge h]
      have hd : |v|/2 ≤ |v-x| := by linarith [lt_of_not_ge h,abs_sub_abs_le_abs_sub v x]
      have hsq := (sq_le_sq₀ (by positivity : 0 ≤ |v|/2) (abs_nonneg _)).mpr hd
      rw [div_pow,sq_abs,sq_abs] at hsq
      have hk' : k v ≤ 4*y/v^2 := by
        apply (div_le_div_iff₀ (by positivity : 0 < (v-x)^2+y^2) (sq_pos_of_ne_zero (abs_pos.mp hpos))).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hsq hy.le,mul_nonneg hy.le (sq_nonneg y)]
      apply le_add_of_nonneg_left (mul_nonneg hM (hk0 v)) |>.trans' (b := 4*y*(g v/v^2)) ?_
      exact (mul_le_mul_of_nonneg_left hk' (hn v)).trans_eq (by ring)
  have hw : Integrable (fun u => M*k u) := hk.const_mul M
  have ht : Integrable (fun u => 4*y*(g u/u^2)) := hJ.const_mul (4*y)
  have H := integral_mono hi (hw.add ht) hpt
  change (∫ u, g u*k u) ≤ ∫ u, M*k u +4*y*(g u/u^2) at H
  rw [integral_add hw ht,integral_const_mul,integral_const_mul] at H
  have mass : (∫ u, k u) = π := by
    simp only [k,div_eq_mul_inv,integral_const_mul,integral_inverse_quadratic x hy]
    field_simp
  rw [mass] at H
  rw [halfPoisson_formula _ _ hy]
  have hid (u : ℝ) : g u*y/((u-x)^2+y^2) = g u*k u := by dsimp [k]; ring
  simp_rw [hid]
  calc
    _ ≤ π⁻¹*(M*π+4*y*(∫ u, g u/u^2)) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by unfold traceMoment; field_simp

end Muskat.Proof
