import Muskat.Two.AffineCorrection

/-! Scale dependence of the centered affine drift of the logarithmic stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Muskat.Two

/-- Subtract the horizontal half-plane through the center, then omit the
disk of radius r about the center. The integration variable is the displacement. -/
def scaleDensity (g : ℝ → ℝ) (r : ℝ) (ζ : ℂ) : ℂ :=
  if r < ‖ζ‖ then (stripSource g ζ : ℂ) / ζ^2 else 0

def centeredDrift (c : ℝ) (g : ℝ → ℝ) (z : ℂ) (r : ℝ) : ℂ :=
  (c : ℂ) * ∫ ζ, scaleDensity (fun x => g (z.re+x)-z.im) r ζ

private def annulusWeight (r R : ℝ) (ζ : ℂ) : ℝ :=
  (Ioc r R).indicator (fun s => (s^2)⁻¹) ‖ζ‖

private lemma polarWeight {r R : ℝ} (hr : 0 < r) (s : ℝ) :
    s ^ (Module.finrank ℝ ℂ - 1) • (Ioc r R).indicator (fun y => (y^2)⁻¹) s =
      (Ioc r R).indicator (fun y => y⁻¹) s := by
  by_cases hs : s ∈ Ioc r R
  · have hs' := hr.trans hs.1
    simp [hs,Complex.finrank_real_complex]
    field_simp
  · simp [hs]

theorem annulusWeight_integral {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    ∫ ζ : ℂ, annulusWeight r R ζ = 2 * volume.real (Metric.ball (0 : ℂ) 1) * Real.log (R/r) := by
  unfold annulusWeight
  rw [integral_fun_norm_addHaar _ (f := (Ioc r R).indicator (fun y => (y^2)⁻¹))]
  simp only [polarWeight hr,integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc]
  have hsub : Ioc r R ⊆ Ioi 0 := fun _ hx => hr.trans hx.1
  rw [inter_eq_left.mpr hsub,
    ← intervalIntegral.integral_of_le hR,integral_inv_of_pos hr (hr.trans_le hR)]
  simp [Complex.finrank_real_complex,smul_eq_mul,mul_assoc]

private theorem integrable_annulusWeight {r R : ℝ} (hr : 0 < r) : Integrable (annulusWeight r R) := by
  apply (integrable_fun_norm_addHaar _ (f := (Ioc r R).indicator (fun y => (y^2)⁻¹))).mpr
  simp only [polarWeight hr]
  have hi : IntegrableOn (fun s : ℝ => s⁻¹) (Icc r R) :=
    (continuousOn_id.inv₀ (fun x hx => ne_of_gt (hr.trans_le hx.1))).integrableOn_compact isCompact_Icc
  exact ((hi.mono_set Ioc_subset_Icc_self).integrable_indicator measurableSet_Ioc).integrableOn

private theorem scaleDensity_measurable {g : ℝ → ℝ} (hg : Continuous g) (r : ℝ) :
    Measurable (scaleDensity g r) :=
  Measurable.ite ((isOpen_lt continuous_const continuous_norm).measurableSet)
    ((Complex.measurable_ofReal.comp (measurable_stripSource hg)).div (measurable_id.pow_const _))
    measurable_const

private theorem scaleDensity_sub_bound (g : ℝ → ℝ) {r R : ℝ} (hR : r ≤ R) (ζ : ℂ) :
    ‖scaleDensity g r ζ - scaleDensity g R ζ‖ ≤ annulusWeight r R ζ := by
  by_cases h : r < ‖ζ‖
  · by_cases h' : R < ‖ζ‖
    · simp [scaleDensity,annulusWeight,h,h',h'.not_ge,Set.indicator]
    · have hmem : ‖ζ‖ ∈ Ioc r R := ⟨h,le_of_not_gt h'⟩
      simp only [scaleDensity,h,h',if_true,if_false,sub_zero,annulusWeight,indicator_of_mem hmem,
        norm_div,Complex.norm_real,Real.norm_eq_abs,norm_pow]
      rw [← one_div]
      gcongr; exact abs_stripSource_le _ _
  · have h' : ¬ R < ‖ζ‖ := fun h' => h (hR.trans_lt h')
    simp [scaleDensity,annulusWeight,h,h',Set.indicator]

theorem integrable_scaleDensity {g : ℝ → ℝ} {H r : ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (hr : 0 < r) : Integrable (scaleDensity g r) := by
  have hbase : Integrable (scaleDensity g 1) := integrable_driftDensity hg hH
  have hsub {r R : ℝ} (h : 0 < r) (h' : r ≤ R) : Integrable (scaleDensity g r - scaleDensity g R) :=
    (integrable_annulusWeight h).mono'
      ((scaleDensity_measurable hg r).sub (scaleDensity_measurable hg R)).aestronglyMeasurable
      (.of_forall (scaleDensity_sub_bound g h'))
  rcases le_total r 1 with h | h
  · simpa only [sub_add_cancel] using (hsub hr h).add hbase
  · simpa only [sub_sub_cancel] using hbase.sub (hsub zero_lt_one h)

private lemma centeredGraph_bound {g : ℝ → ℝ} {H : ℝ} (hg : ∀ x, |g x| ≤ H) (z : ℂ) (x : ℝ) :
    |g (z.re+x)-z.im| ≤ H+|z.im| :=
  (abs_sub ..).trans (add_le_add_left (hg _) _)

/-- Cross-scale drift comparison with the exact annular logarithmic loss.
The bound is independent of the graph and of the center. -/
theorem centeredDrift_radius {g : ℝ → ℝ} {H r R : ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (hr : 0 < r) (hR : r ≤ R) (c : ℝ) (z : ℂ) :
    ‖centeredDrift c g z r - centeredDrift c g z R‖ ≤
      |c| * (2 * volume.real (Metric.ball (0 : ℂ) 1) * Real.log (R/r)) := by
  let G (x : ℝ) := g (z.re+x)-z.im
  have hG : Continuous G := (hg.comp (continuous_const.add continuous_id)).sub continuous_const
  have hi (s : ℝ) (hs : 0 < s) := integrable_scaleDensity hG (centeredGraph_bound hH z) hs
  change ‖(c:ℂ)*(∫ ζ, scaleDensity G r ζ) - (c:ℂ)*(∫ ζ, scaleDensity G R ζ)‖ ≤ _
  rw [← mul_sub, norm_mul, Complex.norm_real,Real.norm_eq_abs,← integral_sub (hi r hr) (hi R (hr.trans_le hR)),
    ← annulusWeight_integral hr hR]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  apply (norm_integral_le_integral_norm _).trans
  exact integral_mono ((hi r hr).sub (hi R (hr.trans_le hR))).norm (integrable_annulusWeight hr)
    (scaleDensity_sub_bound G hR)

/-- The drift at physical radius r is exactly the affine coefficient in
the graph coordinates rescaled by r about the specified center. -/
theorem centeredDrift_eq_rescaled (c : ℝ) (g : ℝ → ℝ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    centeredDrift c g z r = affineDrift c (fun x => (g (z.re+r*x)-z.im)/r) := by
  let G (x : ℝ) := g (z.re+x)-z.im
  let F (x : ℝ) := (g (z.re+r*x)-z.im)/r
  have he (ζ : ℂ) : stripSource G (r • ζ) = stripSource F ζ := by
    have hg : (r • ζ).im < G (r • ζ).re ↔ ζ.im < F ζ.re := by
      simp [Complex.real_smul,F,G,lt_div_iff₀ hr,mul_comm r ζ.im]
    have h0 : (r • ζ).im < 0 ↔ ζ.im < 0 := by
      simpa [Complex.real_smul] using (show r*ζ.im < r*0 ↔ ζ.im < 0 from mul_lt_mul_iff_right₀ hr)
    simp only [stripSource,Set.indicator,below,Set.mem_setOf_eq,hg,h0]
  have hscale (ζ : ℂ) : (r^2) • scaleDensity G r (r • ζ) = driftDensity F ζ := by
    rw [scaleDensity,driftDensity,he,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have his : r < r*‖ζ‖ ↔ 1 < ‖ζ‖ := by nth_rw 1 [← mul_one r]; exact mul_lt_mul_iff_right₀ hr
    simp only [his]
    split_ifs
    · have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      simp only [Complex.real_smul,Complex.ofReal_pow,mul_pow]
      field_simp [hrc]
    · simp
  change (c:ℂ) * (∫ ζ, scaleDensity G r ζ) = (c:ℂ) * (∫ ζ, driftDensity F ζ)
  congr 1
  simp_rw [← hscale]
  rw [integral_smul,volume.integral_comp_smul_of_nonneg _ r (hR := hr.le),
    Complex.finrank_real_complex,smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_smul]

/-- At every center and every positive radius the affine drift depends
continuously on the actual flow time, including on the relative endpoints. -/
theorem continuous_centeredDrift {I : Set ℝ} (S : TwoFluid I) (c : ℝ) (z : ℂ)
    {r : ℝ} (hr : 0 < r) : Continuous (fun t : I => centeredDrift c (S.f t) z r) := by
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  simp_rw [centeredDrift_eq_rescaled _ _ _ hr]
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  let F (t : I) (x : ℝ) := (S.f t (z.re+r*x)-z.im)/r
  have hc (t : I) : Continuous (F t) := by
    have := (hL _ t.2).continuous
    unfold F
    fun_prop
  have hb (t : I) (x : ℝ) : |F t x| ≤ (H+|z.im|)/r := by
    dsimp only [F]
    rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add_left (hH _ t.2 _) _)) hr.le
  apply affineDrift_tendsto (hc t) (fun n => hc (s n)) (fun n => hb (s n))
  intro x
  have h := (continuousHeight S).continuousAt.tendsto.comp
    (hs.prodMk_nhds (tendsto_const_nhds (x := z.re+r*x)))
  exact (h.sub_const _).div_const _

end Muskat.Two
