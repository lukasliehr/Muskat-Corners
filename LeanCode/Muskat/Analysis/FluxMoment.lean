module

public import Muskat.Analysis.FluxPairing

@[expose] public section

/-! Local differentiation of the compact boundary moments used in shell comparison. -/

noncomputable section

open Set Filter MeasureTheory Function Metric Real
open scoped Topology

namespace Muskat.Proof

theorem hasDerivAt_integral_compact_strip {f d : ℝ → ℝ → ℝ} (hf : Continuous (uncurry f))
    (hd : ContinuousOn (uncurry d) (Ioi 0 ×ˢ (univ : Set ℝ)))
    (hder : ∀ t > 0, ∀ x, HasDerivAt (fun s => f s x) (d t x) t)
    {K : Set ℝ} (hK : IsCompact K) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x in K, f s x) (∫ x in K, d t x) t := by
  let I := Icc (t/2) (2*t)
  have hc : ContinuousOn (uncurry d) (I ×ˢ K) := hd.mono
    (fun z hz => ⟨(half_pos ht).trans_le hz.1.1,mem_univ _⟩)
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).bddAbove_image hc.norm
  let μ := volume.restrict K
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have H (s : ℝ) : Continuous (f s) := hf.comp (continuous_const.prodMk continuous_id)
  have H' : Continuous (d t) :=
    hd.comp_continuous (continuous_const.prodMk continuous_id) (fun x => ⟨ht,mem_univ x⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ)
    (Ioo_mem_nhds (half_lt_self ht) (show t < 2*t by linarith))
    (F := f) (F' := d) (bound := fun _ => M)
    (Eventually.of_forall (fun s => (H s).aestronglyMeasurable))
    ((H t).continuousOn.integrableOn_compact hK) H'.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with x hx s hs using
          hM (mem_image_of_mem _ (show (s,x) ∈ I ×ˢ K from ⟨⟨hs.1.le,hs.2.le⟩,hx⟩)))
    (integrable_const _) (ae_of_all _ (fun x s hs => hder s ((half_pos ht).trans hs.1) x))).2

/-- If every sufficiently small positive difference quotient is at least A,
the derivative is at least A at points arbitrarily close to zero. -/
theorem frequently_derivative_ge_of_slope_ge {f d : ℝ → ℝ} (hf : Continuous f)
    (hd : ∀ t > 0, HasDerivAt f (d t) t) {A r : ℝ} (hr : 0 < r)
    (ha : ∀ t > 0, t ≤ r → A ≤ (f t-f 0)/t) :
    ∃ᶠ t in 𝓝[>] (0 : ℝ), A ≤ d t := by
  apply (Metric.nhdsWithin_basis_ball.frequently_iff).mpr
  intro ε hε
  let s := min (ε/2) r
  have hs : 0 < s := lt_min (half_pos hε) hr
  obtain ⟨t,ht,he⟩ := exists_hasDerivAt_eq_slope f d hs hf.continuousOn (fun t ht => hd t ht.1)
  refine ⟨t,⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos ht.1]
                                       exact ht.2.trans ((min_le_left _ _).trans_lt (half_lt_self hε))), ht.1⟩,?_⟩
  rw [he,sub_zero]
  exact ha s hs (min_le_right _ _)

/-- Mass on the compact shell is bounded by the derivative kernel defining the variation. -/
theorem trace_mass_le_variation {h : ℝ → ℝ} (hc : Continuous h) (hn : ∀ x, 0 ≤ h x)
    {M : ℝ} (hm : ∀ x, |h x| ≤ M) {y : ℝ} (hy : 0 < y) :
    (∫ x in Icc y (2*y), h x)/y^2 ≤ (25*π/2)*fluxVariation h y := by
  let J := Icc y (2*y)
  have Hi := integrable_fluxVariation hc hm hy
  have H₁ : (∫ x in J, h x) ≤ ∫ x in J, (25*y^4)*(h x/(x^2+y^2)^2) := by
    apply setIntegral_mono_on (hc.continuousOn.integrableOn_compact isCompact_Icc)
      ((Hi.const_mul _).integrableOn) measurableSet_Icc
    intro x hx
    have HN : 0 < x^2+y^2 := by positivity
    have hX : x^2+y^2 ≤ 5*y^2 := by
      have h := (sq_le_sq₀ (hy.le.trans hx.1) (show 0 ≤ 2*y by positivity)).mpr hx.2
      nlinarith
    have H := (sq_le_sq₀ HN.le (show 0 ≤ 5*y^2 by positivity)).mpr hX
    rw [← mul_div_assoc,le_div_iff₀ (sq_pos_of_pos HN)]
    nlinarith [mul_le_mul_of_nonneg_left H (hn x)]
  rw [integral_const_mul] at H₁
  have H₂ := setIntegral_le_integral (s := J) Hi
    (ae_of_all _ (fun x => div_nonneg (hn x) (sq_nonneg _)))
  change (∫ x in J, h x)/y^2 ≤ _
  rw [div_le_iff₀ (sq_pos_of_pos hy),fluxVariation]
  have HE : (25*π/2)*((2*y^2/π)*(∫ x, h x/(x^2+y^2)^2))*y^2 =
      (25*y^4)*(∫ x, h x/(x^2+y^2)^2) := by field_simp
  exact HE ▸ H₁.trans (mul_le_mul_of_nonneg_left H₂ (by positivity))

end Muskat.Proof
