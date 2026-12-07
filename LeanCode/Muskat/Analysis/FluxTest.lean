module

public import Muskat.Analysis.PoissonRatio

@[expose] public section

/-! Compact tests for the finite normal difference quotients of the Poisson extension. -/

noncomputable section

open Set Filter MeasureTheory Metric Function Real
open scoped Topology

namespace Muskat.Proof

/-- A nonnegative semiconvex shell test supported on [1,2]. -/
def fluxBump (x : ℝ) : ℝ := max 0 (1-(2*x-3)^2)

theorem fluxBump_continuous : Continuous fluxBump := by unfold fluxBump; fun_prop

theorem fluxBump_nonneg (x : ℝ) : 0 ≤ fluxBump x := le_max_left _ _

theorem fluxBump_le_one (x : ℝ) : fluxBump x ≤ 1 :=
  max_le (by norm_num) (sub_le_self _ (sq_nonneg _))

theorem fluxBump_zero {x : ℝ} (hx : x ∉ Icc 1 2) : fluxBump x = 0 := by
  apply max_eq_left
  by_cases h : x < 1
  · nlinarith [sq_nonneg (2*x-2)]
  · have h' : 2 < x := lt_of_not_ge (fun h' => hx ⟨le_of_not_gt h,h'⟩)
    nlinarith [sq_nonneg (2*x-4)]

theorem fluxBump_compact : HasCompactSupport fluxBump := by
  apply (isCompact_Icc (a := 1) (b := 2)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  exact fun _ hx => by by_contra hn; exact hx (fluxBump_zero hn)

def fluxMass := ∫ x, fluxBump x

theorem fluxMass_pos : 0 < fluxMass :=
  fluxBump_continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero fluxBump_compact fluxBump_nonneg
    (x := 3/2) (by norm_num [fluxBump])

theorem fluxBump_second_lower (x w : ℝ) :
    -(8*w^2) ≤ fluxBump (x+w) + fluxBump (x-w) - 2*fluxBump x := by
  by_cases h : 0 ≤ 1-(2*x-3)^2
  · rw [show fluxBump x = 1-(2*x-3)^2 from max_eq_right h]
    nlinarith [le_max_right 0 (1-(2*(x+w)-3)^2),le_max_right 0 (1-(2*(x-w)-3)^2),
      show fluxBump (x+w) = max 0 (1-(2*(x+w)-3)^2) from rfl,
      show fluxBump (x-w) = max 0 (1-(2*(x-w)-3)^2) from rfl]
  · rw [show fluxBump x = 0 from max_eq_left (le_of_not_ge h)]
    nlinarith [fluxBump_nonneg (x+w),fluxBump_nonneg (x-w),sq_nonneg w]

def fluxTest (y x : ℝ) := fluxBump (x/y)/y

theorem fluxTest_mass {y : ℝ} (hy : 0 < y) : (∫ x, fluxTest y x) = fluxMass := by
  simp only [fluxTest,integral_div, Measure.integral_comp_div,abs_of_pos hy,smul_eq_mul,fluxMass]
  field_simp

theorem fluxTest_nonneg {y : ℝ} (hy : 0 < y) (x : ℝ) : 0 ≤ fluxTest y x :=
  div_nonneg (fluxBump_nonneg _) hy.le

theorem fluxTest_le {y : ℝ} (hy : 0 < y) (x : ℝ) : fluxTest y x ≤ 1/y :=
  div_le_div_of_nonneg_right (fluxBump_le_one _) hy.le

theorem fluxTest_zero {y x : ℝ} (hy : 0 < y) (hx : x ∉ Icc y (2*y)) : fluxTest y x = 0 := by
  have H : x/y ∉ Icc 1 2 := fun h => hx ⟨by linarith [(le_div_iff₀ hy).mp h.1],
    (div_le_iff₀ hy).mp h.2⟩
  simp [fluxTest,fluxBump_zero H]

theorem fluxTest_continuous (y : ℝ) : Continuous (fluxTest y) :=
  (fluxBump_continuous.comp (continuous_id.div_const y)).div_const _

theorem fluxTest_compact {y : ℝ} (hy : 0 < y) : HasCompactSupport (fluxTest y) := by
  apply (isCompact_Icc (a := y) (b := 2*y)).of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ isClosed_Icc
  exact fun _ hx => by by_contra hn; exact hx (fluxTest_zero hy hn)

theorem integral_inv_sq_add_sq {s : ℝ} (hs : 0 < s) :
    (∫ w : ℝ, (w^2+s^2)⁻¹) = π/s := by
  have H := halfPoisson_formula (fun _ => (1 : ℝ)) 0 hs
  have h₁ : halfPoisson (fun _ => 1) ⟨0,-s⟩ = 1 := by
    simp [halfPoisson,integral_univ_inv_one_add_sq,Real.pi_ne_zero]
  have he (u : ℝ) : 1*s/((u-0)^2+s^2) = s*(u^2+s^2)⁻¹ := by ring
  simp only [he,integral_const_mul,h₁] at H
  apply (eq_div_iff hs.ne').mpr
  field_simp [Real.pi_ne_zero] at H
  simp only [one_div] at H
  linarith

/-- The subtracted and symmetrized Poisson formula has a bound independent of
the positive height, including at the edges of the test support. -/
theorem poisson_fluxBump_deficit {s : ℝ} (hs : 0 < s) (x : ℝ) :
    -8 ≤ (halfPoisson fluxBump ⟨x,-s⟩ - fluxBump x)/s := by
  let K (w : ℝ) := (w^2+s^2)⁻¹
  let a (w : ℝ) := fluxBump (x+w)
  let b (w : ℝ) := fluxBump (x-w)
  have hK : Integrable K := integrable_inv_sq_add_sq hs
  have ha : Integrable (fun w => a w*K w) := (integrable_poissonRatio
    (fluxBump_continuous.comp (continuous_const.add continuous_id)).measurable
    (fun w => (abs_of_nonneg (fluxBump_nonneg (x+w))).le.trans (fluxBump_le_one _)) hs).congr
      (ae_of_all _ (fun _ => div_eq_mul_inv _ _))
  have hb : Integrable (fun w => b w*K w) := (integrable_poissonRatio
    (fluxBump_continuous.comp (continuous_const.sub continuous_id)).measurable
    (fun w => (abs_of_nonneg (fluxBump_nonneg (x-w))).le.trans (fluxBump_le_one _)) hs).congr
      (ae_of_all _ (fun _ => div_eq_mul_inv _ _))
  have heq : halfPoisson fluxBump ⟨x,-s⟩ = π⁻¹*s*∫ w, a w*K w := by
    rw [halfPoisson_formula _ _ hs, ← integral_add_left_eq_self
      (fun u => fluxBump u*s/((u-x)^2+s^2)) x]
    have he (w : ℝ) : fluxBump (x+w)*s/((x+w-x)^2+s^2) = s*(a w*K w) := by dsimp [a,K]; ring_nf
    simp only [he,integral_const_mul]; ring
  have heq' : (∫ w, a w*K w) = ∫ w, b w*K w := by
    rw [← integral_neg_eq_self (fun w => a w*K w) volume]
    simp [a,b,K,sub_eq_add_neg]
  let g (w : ℝ) := (a w+b w-2*fluxBump x)*K w
  have hneg (w : ℝ) : -16*(1+w^2)⁻¹ ≤ g w := by
    have hsmall := fluxBump_second_lower x w
    have hbig : -2 ≤ a w + b w - 2*fluxBump x := by
      linarith [fluxBump_nonneg (x+w),fluxBump_nonneg (x-w),fluxBump_le_one x,
        show a w = fluxBump (x+w) from rfl,show b w = fluxBump (x-w) from rfl]
    change -16*(1+w^2)⁻¹ ≤ (a w+b w-2*fluxBump x)*(w^2+s^2)⁻¹
    rw [← div_eq_mul_inv, ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    change -(8*w^2) ≤ a w+b w-2*fluxBump x at hsmall
    by_cases hw : w^2 ≤ 1
    · nlinarith [mul_le_mul_of_nonneg_right hsmall (show 0 ≤ 1+w^2 by positivity),
        mul_le_mul_of_nonneg_right hw (sq_nonneg w),sq_nonneg s]
    · nlinarith [mul_le_mul_of_nonneg_right hbig (show 0 ≤ 1+w^2 by positivity),sq_nonneg s]
  have hg (w : ℝ) : g w = (a w*K w + b w*K w) - (2*fluxBump x)*K w := by dsimp [g]; ring
  have hgI : Integrable g := ((ha.add hb).sub (hK.const_mul (2*fluxBump x))).congr
    (ae_of_all _ (fun w => (hg w).symm))
  have HI := integral_mono (integrable_inv_one_add_sq.const_mul (-16)) hgI hneg
  simp_rw [hg] at HI
  have hsum : Integrable (fun w => a w*K w+b w*K w) := ha.add hb
  rw [integral_const_mul,integral_univ_inv_one_add_sq,integral_sub hsum (hK.const_mul _),
    integral_add ha hb, ← heq', integral_const_mul, show (∫ w, K w) = π/s from integral_inv_sq_add_sq hs] at HI
  rw [heq, le_div_iff₀ hs]
  field_simp [Real.pi_ne_zero,hs.ne'] at HI ⊢
  linarith

theorem poisson_fluxBump_far {s x : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hx : 3 < |x|) :
    fluxMass/(10*π)/(x^2+1) ≤ (halfPoisson fluxBump ⟨x,-s⟩ - fluxBump x)/s := by
  have hx0 : fluxBump x = 0 := fluxBump_zero (fun h => by
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one h.1)] at hx; linarith [h.2])
  let D (v : ℝ) := (v-x)^2+s^2
  have hD (v : ℝ) : 0 < D v := by dsimp [D]; positivity
  have hK : Integrable (fun v => fluxBump v/D v) := by
    have H := (fluxBump_continuous.mul ((continuous_const (y := (1 : ℝ))).div (show Continuous D by dsimp [D]; fun_prop)
      (fun v => (hD v).ne'))).integrable_of_hasCompactSupport (μ := volume) fluxBump_compact.mul_right
    simpa [one_div, div_eq_mul_inv,Pi.mul_def,Pi.inv_def] using H 
  have H := integral_mono ((fluxBump_continuous.integrable_of_hasCompactSupport
    fluxBump_compact).div_const (10*(x^2+1))) hK (fun v => by
      by_cases hv : v ∈ Icc 1 2
      · apply div_le_div_of_nonneg_left (fluxBump_nonneg v) (hD v)
        dsimp [D]
        nlinarith [sq_nonneg (v+x),sq_le_sq₀ (lt_of_lt_of_le zero_lt_one hv.1).le (show (0:ℝ)≤2 by norm_num) |>.mpr hv.2,
          sq_le_sq₀ hs.le (show (0:ℝ)≤1 by norm_num) |>.mpr hs',sq_nonneg x]
      · simp [fluxBump_zero hv])
  rw [integral_div] at H
  have he (v : ℝ) : fluxBump v*s/((v-x)^2+s^2) = s*(fluxBump v/D v) := by dsimp [D]; ring
  rw [hx0,sub_zero,halfPoisson_formula _ _ hs]
  simp_rw [he,integral_const_mul]
  calc
    _ = π⁻¹*(fluxMass/(10*(x^2+1))) := by field_simp
    _ ≤ π⁻¹*(∫ v, fluxBump v / D v) := mul_le_mul_of_nonneg_left H (inv_pos.mpr pi_pos).le
    _ = _ := by field_simp

theorem poisson_fluxTest_lower : ∃ c > 0, ∃ C > 0, ∀ {y s : ℝ}, 0 < y → 0 < s → s ≤ y → ∀ x : ℝ,
    c/(x^2+y^2) - C*y^2/(x^2+y^2)^2 ≤ (halfPoisson (fluxTest y) ⟨x,-s⟩ - fluxTest y x)/s := by
  let c := fluxMass/(10*π)
  let C := 100*(8+c)
  have hc : 0 < c := div_pos fluxMass_pos (by positivity)
  have hC : 0 < C := by dsimp [C]; positivity
  have base {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) (v : ℝ) :
      c/(v^2+1) - C/(v^2+1)^2 ≤ (halfPoisson fluxBump ⟨v,-t⟩-fluxBump v)/t := by
    by_cases h : 3 < |v|
    · exact (sub_le_self _ (div_nonneg hC.le (sq_nonneg _))).trans (poisson_fluxBump_far ht ht' h)
    · have hsmall := le_of_not_gt h
      have hh : v^2+1 ≤ 10 := by nlinarith [(sq_le_sq₀ (abs_nonneg v) (by norm_num : (0:ℝ)≤3)).mpr hsmall, sq_abs v]
      have h₁ : c/(v^2+1) ≤ c := div_le_self hc.le (by nlinarith [sq_nonneg v])
      have h₂ : 8+c ≤ C/(v^2+1)^2 := by
        apply (le_div_iff₀ (by positivity)).mpr
        have hsq := (sq_le_sq₀ (by positivity : 0 ≤ v^2+1) (by norm_num : (0:ℝ)≤10)).mpr hh
        dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 8+c by linarith)]
      linarith [poisson_fluxBump_deficit ht v]
  refine ⟨c,hc,C,hC,?_⟩
  intro y s hy hs hsy x
  have he : halfPoisson (fluxTest y) ⟨x,-s⟩ = halfPoisson fluxBump ⟨x/y,-(s/y)⟩/y := by
    unfold halfPoisson
    have H (v : ℝ) : fluxTest y (x - -s*v)*(1+v^2)⁻¹ =
        (fluxBump (x/y - -(s/y)*v)*(1+v^2)⁻¹)/y := by
      rw [fluxTest,show (x - -s*v)/y = x/y - -(s/y)*v by ring]; ring
    simp only [H,integral_div]
    ring
  rw [he,fluxTest]
  have HH := div_le_div_of_nonneg_right (base (div_pos hs hy) ((div_le_one hy).mpr hsy) (x/y)) (sq_nonneg y)
  have hId : ((x/y)^2+1)*y^2 = x^2+y^2 := by field_simp
  convert! HH using 1 <;> field_simp <;> ring

end Muskat.Proof
