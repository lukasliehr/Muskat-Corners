module

public import Muskat.Analysis.NormalTrace
public import Muskat.One.ShellWeights

@[expose] public section

/-! Boundary derivatives of the actual graph parametrization and their shell weights.
The boundary stretch is computed by real differentiation of the boundary trace. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- The derivative of the boundary trace, parametrized by the real axis. -/
def edgeDerivative (x : ℝ) : ℂ := deriv (fun u : ℝ => C.F (u : ℂ)) x

theorem edgeDerivative_measurable : Measurable C.edgeDerivative :=
  measurable_deriv _

theorem edgeDerivative_ae {L : ℝ≥0} (hg : LipschitzWith L g) :
    ∀ᵐ x : ℝ, HasDerivAt (fun u : ℝ => C.F (u : ℂ)) (C.edgeDerivative x) x := by
  let X (t : ℝ) := (C.F (t : ℂ)).re
  let B (t : ℝ) : ℂ := ⟨t,g t⟩
  have hB : LipschitzWith (1+L) B := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,Real.dist_eq]
    have H := Complex.norm_le_abs_re_add_abs_im (B x-B y)
    have h := hg.dist_le_mul x y
    simp only [B,Complex.sub_re,Complex.sub_im] at H
    rw [Real.dist_eq,Real.dist_eq] at h
    push_cast; nlinarith
  have hBV := hB.comp_locallyBoundedVariationOn (C.boundary_strictMono.monotone.monotoneOn
    (s := univ)).locallyBoundedVariationOn
  have he : B ∘ X = fun u : ℝ => C.F (u : ℂ) := by
    funext u
    exact Complex.ext rfl (C.real_boundary u).symm
  have hh : LocallyBoundedVariationOn (B ∘ X) univ := hBV
  rw [he] at hh
  exact hh.ae_differentiableAt.mono fun _ h => h.hasDerivAt

/-- The normal interior limit identifies the actual boundary derivative at almost
every parameter, even when only a Lipschitz graph is given. -/
theorem normal_edgeDerivative {L : ℝ≥0} (hg : LipschitzWith L g) :
    ∀ᵐ x : ℝ, Tendsto (fun t : ℝ => deriv C.F (⟨x,-t⟩ : ℂ)) (𝓝[>] 0) (𝓝 (C.edgeDerivative x)) := by
  filter_upwards [C.edgeDerivative_ae hg] with x hx
  have he (t : ℝ) : (x : ℂ)-(t : ℂ)*Complex.I = ⟨x,-t⟩ := by apply Complex.ext <;> simp
  simpa only [he] using normal_derivative_of_boundary_derivative C.F.continuous C.analytic hx

theorem lintegral_le_bound_of_ae_tendsto {μ : Measure ℝ} {f : ℝ → ℝ → ℝ≥0∞}
    {g : ℝ → ℝ≥0∞} (hm : ∀ t, Measurable (f t))
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun t => f t x) (𝓝[>] (0:ℝ)) (𝓝 (g x)))
    {B : ℝ≥0∞} (hB : ∀ᶠ t in 𝓝[>] (0:ℝ), (∫⁻ x, f t x ∂μ) ≤ B) :
    ∫⁻ x, g x ∂μ ≤ B := by
  calc
    _ = ∫⁻ x, liminf (fun t => f t x) (𝓝[>] (0:ℝ)) ∂μ :=
      lintegral_congr_ae (hlim.mono (fun x hx => hx.liminf_eq.symm))
    _ ≤ _ := lintegral_liminf_le hm
    _ ≤ _ := liminf_le_of_frequently_le' hB.frequently

/-- A common, actual boundary stretch supplies both shell estimates. The reciprocal
is interpreted in the extended nonnegative reals, and so detects zeros of the trace. -/
theorem edge_shell_bounds {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) :
    ∃ K > 0, ∃ B > 0, ∃ r > 0, ∀ {y : ℝ}, 0 < y → y ≤ r →
      (∫⁻ x in shell y, ENNReal.ofReal (‖C.edgeDerivative x‖^2)) ≤ ENNReal.ofReal (K*C.rayRadius y^2/y) ∧
      (∫⁻ x in shell y, (ENNReal.ofReal (‖C.edgeDerivative x‖^2))⁻¹) ≤ ENNReal.ofReal (B*y^3/C.rayRadius y^2) := by
  obtain ⟨K,hK,r₁,hr₁,HS⟩ := C.square_shell_bound hg.continuous hs
  obtain ⟨B,hB,r₂,hr₂,HB⟩ := C.inverse_square_shell_bound hg.continuous hs
  refine ⟨K,hK,B,hB,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro y hy hyr
  let k (t x : ℝ) := ‖deriv C.F (⟨x,-t⟩ : ℂ)‖^2
  have cm (t : ℝ) : Continuous (fun x : ℝ => (⟨x,-t⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hm (t : ℝ) : Measurable (k t) := ((measurable_deriv C.F).comp (cm t).measurable).norm.pow_const _
  have hn (t : ℝ) (ht : 0 < t) (x : ℝ) : 0 < k t x := sq_pos_of_pos (norm_pos_iff.mpr (fun he =>
    (C.deriv_re (⟨x,-t⟩ : ℂ) (neg_lt_zero.mpr ht)).ne' (congrArg Complex.re he)))
  have hc (t : ℝ) (ht : 0 < t) : Continuous (k t) := continuous_iff_continuousAt.mpr (fun x =>
    (((C.analytic.deriv _ (show (⟨x,-t⟩ : ℂ).im < 0 from neg_lt_zero.mpr ht)).continuousAt.comp
      (f := fun x : ℝ => (⟨x,-t⟩ : ℂ)) (cm t).continuousAt).norm.pow 2))
  have hlim := ae_restrict_of_ae (s := shell y) (C.normal_edgeDerivative hg)
  have hpos := HS y hy (hyr.trans (min_le_left _ _))
  have hneg := HB y hy (hyr.trans (min_le_right _ _))
  constructor
  · apply lintegral_le_bound_of_ae_tendsto (f := fun t x => ENNReal.ofReal (k t x))
      (fun t => (hm t).ennreal_ofReal) (hlim.mono (fun x hx => (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.norm.pow 2))))
    filter_upwards [self_mem_nhdsWithin,hpos] with t ht HH
    have hi : IntegrableOn (k t) (shell y) := ((hc t ht).continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => (hn t ht x).le))]
    exact ENNReal.ofReal_le_ofReal HH
  · apply lintegral_le_bound_of_ae_tendsto (f := fun t x => (ENNReal.ofReal (k t x))⁻¹)
      (fun t => (hm t).ennreal_ofReal.inv) (hlim.mono (fun x hx => ((show Continuous (fun x : ℝ≥0∞ => x⁻¹) by fun_prop).continuousAt.tendsto.comp (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.norm.pow 2)))))
    filter_upwards [self_mem_nhdsWithin,hneg] with t ht HH
    have hi : IntegrableOn (fun x => (k t x)⁻¹) (shell y) := (((hc t ht).inv₀ (fun x => (hn t ht x).ne')).continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left
    simp_rw [← ENNReal.ofReal_inv_of_pos (hn t ht _)]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun x => inv_nonneg.mpr (hn t ht x).le))]
    exact ENNReal.ofReal_le_ofReal HH

end Muskat.Proof.CornerChart
