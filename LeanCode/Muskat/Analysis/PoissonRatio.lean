module

public import Muskat.Analysis.HalfplanePoisson

@[expose] public section

/-! # The Poisson ratio and its logarithmic derivative on an interior ray -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology
namespace Muskat.Proof

def poissonRatio (k : ℝ → ℝ) (y : ℝ) : ℝ :=
  π⁻¹ * ∫ u : ℝ, k u / (u^2+y^2)

theorem integrable_inv_sq_add_sq {y : ℝ} (hy : 0 < y) :
    Integrable (fun u : ℝ => (u^2+y^2)⁻¹) := by
  let m := min 1 (y^2)
  have hm : 0 < m := lt_min (by norm_num) (sq_pos_of_pos hy)
  refine (integrable_inv_one_add_sq.const_mul m⁻¹).mono' (by fun_prop) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (u^2+y^2)⁻¹), ← mul_inv]
  apply inv_anti₀ (mul_pos hm (by positivity))
  dsimp only [m]
  nlinarith [min_le_right (1:ℝ) (y^2), mul_le_mul_of_nonneg_right (min_le_left (1:ℝ) (y^2)) (sq_nonneg u)]

theorem integrable_poissonRatio {k : ℝ → ℝ} (hk : Measurable k) {M : ℝ}
    (hM : ∀ u, |k u| ≤ M) {y : ℝ} (hy : 0 < y) : Integrable (fun u => k u / (u^2+y^2)) := by
  refine ((integrable_inv_sq_add_sq hy).const_mul M).mono'
    ((hk.div ((measurable_id.pow_const 2).add measurable_const)).aestronglyMeasurable) ?_
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (by positivity : 0 ≤ u^2+y^2), div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hM u) (by positivity)

theorem poissonRatio_antitone {k : ℝ → ℝ} (hk : Measurable k) (hn : ∀ u, 0 ≤ k u)
    {M : ℝ} (hM : ∀ u, |k u| ≤ M) : AntitoneOn (poissonRatio k) (Ioi 0) := by
  intro y hy z hz hyz
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr pi_pos.le)
  apply integral_mono (integrable_poissonRatio hk hM hz) (integrable_poissonRatio hk hM hy)
  intro u
  exact div_le_div_of_nonneg_left (hn u) (by positivity [hy.out]) (by nlinarith [sq_le_sq' (by linarith [hy.out,hz.out]) hyz])

theorem poissonRatio_doubling {k : ℝ → ℝ} (hk : Measurable k) (hn : ∀ u, 0 ≤ k u)
    {M : ℝ} (hM : ∀ u, |k u| ≤ M) {y : ℝ} (hy : 0 < y) :
    poissonRatio k y ≤ 4 * poissonRatio k (2*y) := by
  have hint := (integrable_poissonRatio hk hM (show 0 < 2*y by positivity)).const_mul 4
  have H := integral_mono (integrable_poissonRatio hk hM hy) hint (fun u => by
    change k u / (u^2+y^2) ≤ 4 * (k u/(u^2+(2*y)^2))
    field_simp
    nlinarith [mul_nonneg (hn u) (sq_nonneg u)])
  rw [integral_const_mul] at H
  unfold poissonRatio
  linarith [mul_le_mul_of_nonneg_left H (inv_nonneg.mpr pi_pos.le)]

theorem hasDerivAt_poissonRatio {k : ℝ → ℝ} (hk : Measurable k) {M : ℝ}
    (hM : ∀ u, |k u| ≤ M) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (poissonRatio k) (-(2*y/π) * ∫ u : ℝ, k u / (u^2+y^2)^2) y := by
  let f := fun (x u : ℝ) => k u / (u^2+x^2)
  let d := fun (x u : ℝ) => -2*x * (k u/(u^2+x^2)^2)
  let a := y/2
  have ha : 0 < a := by dsimp [a]; positivity
  have hs : Ioo a (2*y) ∈ 𝓝 y := Ioo_mem_nhds (by dsimp [a]; linarith) (by linarith)
  have hm : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hg (u x : ℝ) (hx : x ∈ Ioo a (2*y)) :
      ‖d x u‖ ≤ (2*M/a) * (u^2+a^2)⁻¹ := by
    have hxp := ha.trans hx.1
    have h₁ : a * x ≤ u^2 + x^2 := by nlinarith [mul_nonneg hxp.le (sub_nonneg.mpr hx.1.le),sq_nonneg u]
    have h₂ : u^2+a^2 ≤ u^2+x^2 := by nlinarith [sq_le_sq' (by linarith) hx.1.le]
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    dsimp [d]
    rw [abs_mul, abs_of_neg (by linarith : -2*x < 0), abs_div,
      abs_of_nonneg (sq_nonneg (u^2+x^2)), ← div_eq_mul_inv, div_div]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left h₃ hm,
      mul_le_mul_of_nonneg_right (hM u) (mul_nonneg hxp.le (mul_nonneg ha.le (by positivity : 0 ≤ u^2+a^2)))]
  have hdiff (u x : ℝ) (hx : x ∈ Ioo a (2*y)) :
      HasDerivAt (fun x => f x u) (d x u) x := by
    have hxpos := ha.trans hx.1
    apply (((hasDerivAt_const x (k u)).div (((hasDerivAt_id x).pow 2).const_add (u^2))
      (show u^2+x^2 ≠ 0 by positivity))).congr_deriv
    dsimp [d]
    ring
  have hfM (x : ℝ) : Measurable (f x) := hk.div ((measurable_id.pow_const 2).add measurable_const)
  have hdM : Measurable (d y) :=
    measurable_const.mul (hk.div (((measurable_id.pow_const 2).add measurable_const).pow_const 2))
  have HI := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (F := f) (F' := d) (Eventually.of_forall (fun x => (hfM x).aestronglyMeasurable))
    (integrable_poissonRatio hk hM hy) hdM.aestronglyMeasurable
    (ae_of_all _ fun u x hx => hg u x hx)
    ((integrable_inv_sq_add_sq ha).const_mul (2*M/a))
    (ae_of_all _ fun u x hx => hdiff u x hx)).2.const_mul π⁻¹
  apply HI.congr_deriv
  simp only [d, integral_const_mul]
  ring

end Muskat.Proof
