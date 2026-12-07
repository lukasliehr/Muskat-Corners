module

public import Muskat.Analysis.FluxTest

@[expose] public section

/-! Pairing the finite Poisson difference quotient with compact shell data. -/

noncomputable section

open Set Filter MeasureTheory Function Real
open scoped Topology

namespace Muskat.Proof

theorem halfPoisson_pairing {k h : ℝ → ℝ} (ck : Continuous k) (ik : Integrable k)
    (nk : ∀ x, 0 ≤ k x) (ch : Continuous h) {M : ℝ} (hm : ∀ x, |h x| ≤ M)
    {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => k x * halfPoisson h ⟨x,-s⟩) ∧
    Integrable (fun x => h x * halfPoisson k ⟨x,-s⟩) ∧
    (∫ x, k x * halfPoisson h ⟨x,-s⟩) = ∫ x, h x * halfPoisson k ⟨x,-s⟩ := by
  let K (v : ℝ) := s*(v^2+s^2)⁻¹
  let g (x v : ℝ) := k x * (h v * K (v-x))
  have kin : Integrable K := (integrable_inv_sq_add_sq hs).const_mul _
  have hk (x : ℝ) : 0 ≤ K x := by dsimp [K]; positivity
  have hcK : Continuous K := continuous_const.mul
    (((continuous_id.pow 2).add continuous_const).inv₀ (fun x => by change x^2+s^2 ≠ 0; positivity))
  have HG : Integrable (uncurry g) (volume.prod volume) := by
    have H := (measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp_of_integrable
      (ik.mul_prod kin)
    apply (H.const_mul M).mono' (show Continuous (uncurry g) from
      (ck.comp continuous_fst).mul ((ch.comp continuous_snd).mul (hcK.comp (continuous_snd.sub continuous_fst)))).aestronglyMeasurable
    filter_upwards with ⟨x,v⟩
    change |k x*(h v*K (v-x))| ≤ M*(k x*K (v-x))
    rw [abs_mul,abs_mul,abs_of_nonneg (nk x),abs_of_nonneg (hk _)]
    nlinarith [mul_le_mul_of_nonneg_right (hm v) (mul_nonneg (nk x) (hk (v-x)))]
  have L (x : ℝ) : k x*halfPoisson h ⟨x,-s⟩ = π⁻¹*∫ v, g x v := by
    have he (v : ℝ) : h v*s/((v-x)^2+s^2) = h v*K (v-x) := by dsimp [K]; ring
    change k x * halfPoisson h ⟨x,-s⟩ = π⁻¹ * ∫ v, k x*(h v*K (v-x))
    rw [integral_const_mul,halfPoisson_formula _ _ hs]
    simp_rw [he]; ring
  have R (v : ℝ) : h v*halfPoisson k ⟨v,-s⟩ = π⁻¹*∫ x, g x v := by
    have he (x : ℝ) : g x v = h v*(k x*s/((x-v)^2+s^2)) := by dsimp [g,K]; rw [← neg_sub x v,neg_sq]; ring
    simp_rw [he]
    rw [integral_const_mul, halfPoisson_formula _ _ hs]
    ring
  have hl := HG.integral_prod_left.const_mul π⁻¹
  have hr := HG.integral_prod_right.const_mul π⁻¹
  refine ⟨hl.congr (ae_of_all _ (fun x => (L x).symm)),
    hr.congr (ae_of_all _ (fun x => (R x).symm)), ?_⟩
  simp_rw [L,R]
  rw [integral_const_mul,integral_const_mul,integral_integral_swap HG]

def fluxVariation (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  (2*y^2/π)*(∫ x, h x/(x^2+y^2)^2)

theorem integrable_fluxVariation {h : ℝ → ℝ} (ch : Continuous h) {M : ℝ}
    (hm : ∀ x, |h x| ≤ M) {y : ℝ} (hy : 0 < y) : Integrable (fun x : ℝ => h x/(x^2+y^2)^2) := by
  apply ((integrable_inv_sq_add_sq hy).const_mul (M/y^2)).mono'
    (show Continuous (fun x : ℝ => h x/(x^2+y^2)^2) by fun_prop (disch := intros; positivity)).aestronglyMeasurable
  filter_upwards with x
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (x^2+y^2)),← div_eq_mul_inv]
  rw [div_le_div_iff₀ (by positivity) (by positivity),div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  have H := mul_le_mul_of_nonneg_right (hm x) (mul_nonneg (sq_nonneg y) (show 0 ≤ x^2+y^2 by positivity))
  have hm₀ := (abs_nonneg _).trans (hm x)
  nlinarith [mul_nonneg hm₀ (mul_nonneg (sq_nonneg x) (show 0 ≤ x^2+y^2 by positivity))]

/-- At every small positive vertical difference, the tested normal flux controls the
ray ratio up to its logarithmic variation. -/
theorem fluxPairing_lower : ∃ c > 0, ∃ C > 0, ∀ {h : ℝ → ℝ}, Continuous h → (∀ x, 0 ≤ h x) →
    ∀ {M : ℝ}, (∀ x, |h x| ≤ M) → ∀ {y s : ℝ}, 0 < y → 0 < s → s ≤ y →
      c*poissonRatio h y - C*fluxVariation h y ≤
        (∫ x, fluxTest y x * (halfPoisson h ⟨x,-s⟩ - h x))/s := by
  obtain ⟨k,hk,B,hB,hker⟩ := poisson_fluxTest_lower
  refine ⟨k*π,mul_pos hk pi_pos,B*π/2,by positivity,?_⟩
  intro h hc hn M hM y s hy hs hsy
  let m := fluxTest y
  have hm : Integrable m := (fluxTest_continuous y).integrable_of_hasCompactSupport (fluxTest_compact hy)
  have ih : Integrable (fun x => m x * h x) := ((fluxTest_continuous y).mul hc).integrable_of_hasCompactSupport
    (fluxTest_compact hy).mul_right
  have ih' : Integrable (fun x => h x*m x) := ih.congr (ae_of_all _ (fun x => mul_comm _ _))
  obtain ⟨hleft,hright,heq⟩ := halfPoisson_pairing (fluxTest_continuous y) hm
    (fluxTest_nonneg hy) hc hM hs
  have hlop : Integrable (fun x => k*(h x/(x^2+y^2))) :=
    (integrable_poissonRatio hc.measurable hM hy).const_mul _
  have hrop : Integrable (fun x => (B*y^2)*(h x/(x^2+y^2)^2)) :=
    (integrable_fluxVariation hc hM hy).const_mul _
  have H := integral_mono (hlop.sub hrop) ((hright.sub ih').div_const s) (fun x => by
    have hh := mul_le_mul_of_nonneg_left (hker hy hs hsy x) (hn x)
    change k*(h x/(x^2+y^2))-(B*y^2)*(h x/(x^2+y^2)^2) ≤ (h x*halfPoisson m ⟨x,-s⟩-h x*m x)/s
    convert! hh using 1 <;> ring)
  change (∫ x, (fun a => k*(h a/(a^2+y^2))) x - (B*y^2)*(h x/(x^2+y^2)^2)) ≤
    ∫ x, (h x * halfPoisson m ⟨x,-s⟩ - h x*m x)/s at H
  rw [integral_sub hlop hrop,integral_const_mul,integral_const_mul,integral_div,
    integral_sub hright ih',← heq] at H
  simp_rw [mul_sub]
  rw [integral_sub hleft ih]
  change _ ≤ ((∫ x, m x*halfPoisson h ⟨x,-s⟩)-(∫ x, m x*h x))/s
  have he2 : (∫ x, m x*h x) = ∫ x, h x*m x := integral_congr_ae (ae_of_all _ (fun x => mul_comm _ _))
  rw [he2]
  apply le_trans _ H
  dsimp only [poissonRatio,fluxVariation]
  apply le_of_eq; field_simp

end Muskat.Proof
