module

public import Muskat.One.ShellWeights

@[expose] public section

/-! Scale-uniform distortion of arcs of the actual boundary parametrization. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem integral_const_Icc_real {a b : ℝ} (hab : a ≤ b) (t : ℝ) :
    (∫ _ : ℝ in Icc a b, t) = (b-a)*t := by
  rw [setIntegral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),
    smul_eq_mul]

theorem sq_integral_Icc_le {a b : ℝ} (hab : a < b) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in Icc a b, f x)^2 ≤ (b-a)*(∫ x in Icc a b, f x^2) := by
  let J := Icc a b
  let m := (∫ x in J, f x)/(b-a)
  have he (x : ℝ) : (f x-m)^2 = (f x^2-(2*m)*f x)+m^2 := by ring
  have H := integral_nonneg (f := fun x => (f x-m)^2) (μ := volume.restrict J) (fun x => sq_nonneg (f x-m))
  simp_rw [he] at H
  have hs : IntegrableOn (fun x => f x^2) J := (hf.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hp : IntegrableOn (fun x => (2*m)*f x) J := (hf.const_mul _).continuousOn.integrableOn_compact isCompact_Icc
  have hd : IntegrableOn (fun x => f x^2-(2*m)*f x) J := hs.sub hp
  rw [integral_add hd (integrableOn_const isCompact_Icc.measure_lt_top.ne),integral_sub hs hp,
    integral_const_mul,integral_const_Icc_real hab.le] at H
  change _ ≤ (b-a)*(∫ x in J,f x^2)
  have hm : m*(b-a) = ∫ x in J,f x := div_mul_cancel₀ _ (sub_pos.mpr hab).ne'
  rw [← hm] at H ⊢
  nlinarith only [mul_nonneg H (sub_pos.mpr hab).le]

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- The upper square estimate and a lower estimate with a free comparison stretch
hold for every real interval in a dyadic shell. -/
theorem boundary_increment_bounds {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ K > 0, ∃ B > 0, ∃ r > 0, ∀ {y u v : ℝ}, 0 < y → y ≤ r → u < v → Icc u v ⊆ shell y →
      let h := (C.F v).re - (C.F u).re
      h^2 ≤ (v-u)*(K*C.rayRadius y^2/y) ∧
      ∀ a > 0, a*(v-u) ≤ (1+(C.slopeBound : ℝ))*h + a^3*(B*y^3/C.rayRadius y^2) := by
  obtain ⟨K,hK,r₁,hr₁,h₁⟩ := C.square_shell_bound hg hs
  obtain ⟨B,hB,r₂,hr₂,h₂⟩ := C.inverse_square_shell_bound hg hs
  refine ⟨K,hK,B,hB,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro y u v hy hyr huv hJ h
  let z (x t : ℝ) : ℂ := ⟨x,-t⟩
  let X (t x : ℝ) := (C.F (z x t)).re
  let D (t x : ℝ) := deriv C.F (z x t)
  let J := Icc u v
  have hX (x : ℝ) : Continuous (fun t => X t x) :=
    Complex.continuous_re.comp (C.F.continuous.comp (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_const.prodMk continuous_id.neg)))
  have htend : Tendsto (fun t => X t v-X t u) (𝓝[>] (0 : ℝ)) (𝓝 h) := by
    have H := (((hX v).sub (hX u)).continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
    have Z (x : ℝ) : z x 0 = (x : ℂ) := by apply Complex.ext <;> simp [z]
    simpa [h,X,Z,Pi.sub_def] using H
  have HH : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (X t v-X t u)^2 ≤ (v-u)*(K*C.rayRadius y^2/y) ∧
      ∀ a > 0, a*(v-u) ≤ (1+(C.slopeBound : ℝ))*(X t v-X t u) + a^3*(B*y^3/C.rayRadius y^2) := by
    filter_upwards [self_mem_nhdsWithin, h₁ y hy (hyr.trans (min_le_left _ _)),
      h₂ y hy (hyr.trans (min_le_right _ _))] with t ht hone htwo
    change 0 < t at ht
    have hz (x : ℝ) : (z x t).im < 0 := neg_lt_zero.mpr ht
    have hzC : Continuous (fun x => z x t) := Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)
    have hD : Continuous (D t) := continuous_iff_continuousAt.mpr (fun x =>
      (C.analytic.deriv _ (hz x)).continuousAt.comp (f := fun x => z x t) hzC.continuousAt)
    have hn (x : ℝ) : 0 < ‖D t x‖ := norm_pos_iff.mpr (fun he => (C.deriv_re _ (hz x)).ne' (congrArg Complex.re he))
    have HR (x : ℝ) : HasDerivAt (X t) (D t x).re x := by
      have E (a : ℝ) : z a t = (a : ℂ) - (t : ℂ)*Complex.I := by apply Complex.ext <;> simp [z]
      have hline : HasDerivAt (fun a => z a t) 1 x := by
        simp_rw [E]; exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt.sub_const _
      have H := ((C.analytic _ (hz x)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
        (f := fun x => z x t) x hline
      simpa [X,D,Function.comp_def] using Complex.reCLM.hasFDerivAt.comp_hasDerivAt x H
    have hre := Complex.continuous_re.comp hD
    have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := u) (b := v)
      (fun x _ => HR x) (hre.intervalIntegrable _ _)
    rw [intervalIntegral.integral_of_le huv.le,← integral_Icc_eq_integral_Ioc] at hi
    have hsq := sq_integral_Icc_le huv hre
    change (∫ x in J, (D t x).re)^2 ≤ (v-u)*(∫ x in J,(D t x).re^2) at hsq
    rw [hi] at hsq
    have hregular := (hD.norm.pow 2).continuousOn.integrableOn_compact (μ := volume)
      (isCompact_Icc (a := -(2*y)) (b := 2*y))
    have hreg : IntegrableOn (fun x => ‖D t x‖^2) (shell y) := hregular.mono_set inter_subset_left
    have hreg' : IntegrableOn (fun x => (‖D t x‖^2)⁻¹) (shell y) :=
      (((hD.norm.pow 2).inv₀ (fun x => pow_ne_zero _ (hn x).ne')).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set inter_subset_left
    have hbnd := setIntegral_mono_on ((hre.pow 2).continuousOn.integrableOn_compact isCompact_Icc)
      (hreg.mono_set hJ) measurableSet_Icc (fun x _ => sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _)]; exact Complex.abs_re_le_norm _))
    have hsub := setIntegral_mono_set hreg (ae_of_all _ (fun x => sq_nonneg _)) (ae_of_all _ (fun x hx => hJ hx))
    refine ⟨hsq.trans (mul_le_mul_of_nonneg_left ((hbnd.trans hsub).trans hone) (sub_pos.mpr huv).le),?_⟩
    intro a ha
    have hscalar (x : ℝ) : a ≤ (1+C.slopeBound)*(D t x).re + a^3*(‖D t x‖^2)⁻¹ := by
      have hsl := C.deriv_slope _ (hz x)
      have hr := C.deriv_re _ (hz x)
      have H := Complex.norm_le_abs_re_add_abs_im (D t x)
      change |(D t x).im| ≤ _ at hsl
      change 0 < (D t x).re at hr
      rw [abs_of_pos hr] at H
      by_cases h : a ≤ ‖D t x‖
      · nlinarith [mul_nonneg (pow_nonneg ha.le 3) (inv_nonneg.mpr (sq_nonneg ‖D t x‖))]
      · have Ha : a ≤ a^3*(‖D t x‖^2)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos (hn x))]
          nlinarith [mul_le_mul_of_nonneg_left ((sq_le_sq₀ (hn x).le ha.le).mpr (le_of_not_ge h)) ha.le]
        linarith [mul_nonneg (show 0 ≤ 1+(C.slopeBound : ℝ) by positivity) hr.le]
    have hsub' := (setIntegral_mono_set hreg' (ae_of_all _ (fun x => inv_nonneg.mpr (sq_nonneg _)))
      (ae_of_all _ (fun x hx => hJ hx))).trans htwo
    have hI₁ : IntegrableOn (fun x => (1+C.slopeBound)*(D t x).re) J :=
      (hre.const_mul _).continuousOn.integrableOn_compact isCompact_Icc
    have hI₂ : IntegrableOn (fun x => a^3*(‖D t x‖^2)⁻¹) J := (hreg'.mono_set hJ).const_mul _
    have hconst : IntegrableOn (fun _ : ℝ => a) J volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
    have H := integral_mono (μ := volume.restrict J) hconst
      (hI₁.add hI₂) hscalar
    change (∫ _ in Icc u v, a) ≤ ∫ x in J, (1+C.slopeBound)*(D t x).re + a^3*(‖D t x‖^2)⁻¹ at H
    rw [integral_const_Icc_real huv.le,integral_add hI₁ hI₂,integral_const_mul,integral_const_mul,hi] at H
    change (∫ x in J, (‖D t x‖^2)⁻¹) ≤ _ at hsub'
    rw [mul_comm a (v-u)]
    exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left hsub' (pow_nonneg ha.le 3)) _)
  exact ⟨le_of_tendsto (htend.pow 2) (HH.mono fun _ => And.left), fun a ha =>
    ge_of_tendsto ((htend.const_mul _).add_const _) (HH.mono fun _ h => h.2 a ha)⟩

end CornerChart
end Muskat.Proof
