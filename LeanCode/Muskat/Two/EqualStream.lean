module

public import Muskat.Analysis.Weak

@[expose] public section

/-! The renormalized logarithmic kernel for the equal-viscosity stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Muskat.Two

/-- Horizontal derivative of the planar logarithmic Green kernel, with the
factor 1/(2π) incorporated in the physical coefficient of the stream. -/
def logKernel (z : ℂ) : ℝ := (z⁻¹).re

/-- Subtract the constant kernel value at the origin and the linear term
outside the unit disk. -/
def kernelBracket (z ζ : ℂ) : ℝ :=
  logKernel (z-ζ) - logKernel (-ζ) + if 1 < ‖ζ‖ then (z / ζ^2).re else 0

def stripSource (g : ℝ → ℝ) (ζ : ℂ) : ℝ :=
  (below g).indicator (fun _ => 1) ζ - (below (fun _ => 0)).indicator (fun _ => 1) ζ

def renormalizedStream (c : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  -c * ∫ ζ, stripSource g ζ * kernelBracket z ζ

theorem abs_stripSource_le (g : ℝ → ℝ) (ζ : ℂ) : |stripSource g ζ| ≤ 1 := by
  by_cases h : ζ ∈ below g <;> by_cases k : ζ ∈ below (fun _ => 0) <;>
    simp [stripSource,h,k]

theorem measurable_stripSource {g : ℝ → ℝ} (hg : Continuous g) : Measurable (stripSource g) :=
  (measurable_const.indicator (Proof.isOpen_below hg).measurableSet).sub
    (measurable_const.indicator (Proof.isOpen_below continuous_const).measurableSet)

theorem measurable_kernelBracket (z : ℂ) : Measurable (kernelBracket z) := by
  unfold kernelBracket logKernel
  have hm : MeasurableSet {ζ : ℂ | 1 < ‖ζ‖} := (isOpen_lt continuous_const continuous_norm).measurableSet
  exact ((by fun_prop : Measurable (fun ζ : ℂ => ((z-ζ)⁻¹).re)).sub (by fun_prop)).add
    (Measurable.ite hm (by fun_prop) measurable_const)

/-- Outside twice the observation radius, the exact remainder is quadratic
in the observation point and decays cubically in the integration variable. -/
theorem kernelBracket_tail (z ζ : ℂ) (hζ : 1 < ‖ζ‖) (hz : 2*‖z‖ ≤ ‖ζ‖) :
    |kernelBracket z ζ| ≤ 2*‖z‖^2 / ‖ζ‖^3 := by
  have hp : 0 < ‖ζ‖ := by linarith
  have hn : ζ ≠ 0 := norm_pos_iff.mp hp
  have hd : ‖ζ‖ / 2 ≤ ‖z-ζ‖ := by
    have := norm_sub_norm_le ζ z
    rw [norm_sub_rev ζ z] at this
    linarith
  have hdn : z-ζ ≠ 0 := norm_pos_iff.mp (by linarith)
  have heq : (z-ζ)⁻¹ - (-ζ)⁻¹ + z/ζ^2 = z^2 / (ζ^2*(z-ζ)) := by
    field_simp [hn,hdn]
    ring
  rw [kernelBracket,if_pos hζ,logKernel,logKernel,← Complex.sub_re,← Complex.add_re,heq]
  calc
    _ ≤ ‖z^2 / (ζ^2*(z-ζ))‖ := Complex.abs_re_le_norm _
    _ = ‖z‖^2 / (‖ζ‖^2*‖z-ζ‖) := by simp
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      nlinarith only [mul_nonneg (mul_nonneg (sq_nonneg ‖z‖) (sq_nonneg ‖ζ‖)) (sub_nonneg.mpr hd)]

theorem locallyIntegrable_logKernel : LocallyIntegrable logKernel := by
  apply locallyIntegrable_of_norm_le_rpow (by simp [Complex.finrank_real_complex])
    (α := 1) (C := 1) (by simp [Complex.finrank_real_complex])
  · filter_upwards with ζ
    simpa only [logKernel,Real.norm_eq_abs, Real.rpow_neg_one,one_mul,norm_inv] using Complex.abs_re_le_norm ζ⁻¹
  · exact (by fun_prop : Measurable (fun ζ : ℂ => ζ⁻¹.re)).aestronglyMeasurable

theorem translated_kernel_locallyIntegrable (z : ℂ) :
    LocallyIntegrable (fun ζ : ℂ => logKernel (z-ζ)) := by
  rw [locallyIntegrable_iff]
  intro K hK
  apply ((volume.measurePreserving_sub_left z).integrableOn_image
    (Homeomorph.subLeft z).measurableEmbedding (f := logKernel) (s := K)).mp
  exact locallyIntegrable_logKernel.integrableOn_isCompact (hK.image (continuous_const.sub continuous_id))

/-- The polar area factor converts the remote cubic decay to an integrable
one-dimensional inverse square. -/
theorem integrable_cubicTail :
    Integrable (fun ζ : ℂ => if 1 < ‖ζ‖ then (‖ζ‖^3)⁻¹ else 0) := by
  apply (integrable_fun_norm_addHaar volume (f := fun r : ℝ => if 1 < r then (r^3)⁻¹ else 0)).mpr
  have h := integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num) (c := 1) zero_lt_one
  apply ((h.integrable_indicator measurableSet_Ioi).integrableOn (s := Ioi 0)).congr_fun _ measurableSet_Ioi
  intro r hr
  by_cases hr1 : 1 < r
  · have hr0 : r ≠ 0 := ne_of_gt hr
    simp [Complex.finrank_real_complex, hr1]
    field_simp
  · simp [hr1,Complex.finrank_real_complex]

theorem integrable_kernelBracket (z : ℂ) : Integrable (kernelBracket z) := by
  let R := 2*‖z‖+2
  let K := Metric.closedBall (0 : ℂ) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hmeas : MeasurableSet K := hK.measurableSet
  have hfar : IntegrableOn (kernelBracket z) Kᶜ := by
    apply (integrable_cubicTail.integrableOn.const_mul (2*‖z‖^2)).mono'
      (measurable_kernelBracket z).aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict hmeas.compl] with ζ hζ
    have hR : R < ‖ζ‖ := by simpa [K] using hζ
    have hζ' : 1 < ‖ζ‖ := by dsimp [R] at hR; linarith [norm_nonneg z]
    simpa [hζ',div_eq_mul_inv] using kernelBracket_tail z ζ hζ' (by dsimp [R] at hR; linarith)
  have hnear : IntegrableOn (kernelBracket z) K := by
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hlinear : IntegrableOn (fun ζ : ℂ => if 1 < ‖ζ‖ then (z/ζ^2).re else 0) K := by
      apply (integrable_const ‖z‖).mono'
      · apply Measurable.aestronglyMeasurable
        exact Measurable.ite ((isOpen_lt continuous_const continuous_norm).measurableSet)
          (by fun_prop) measurable_const
      · filter_upwards with ζ
        by_cases hp : 1 < ‖ζ‖
        · simp only [hp,if_pos,Real.norm_eq_abs]
          apply (Complex.abs_re_le_norm _).trans
          rw [norm_div,norm_pow]
          exact div_le_self (norm_nonneg _) (by nlinarith)
        · simp [hp]
    have hk0 := (translated_kernel_locallyIntegrable 0).integrableOn_isCompact hK
    exact (((translated_kernel_locallyIntegrable z).integrableOn_isCompact hK).sub
      (by simpa using hk0)).add hlinear
  simpa only [union_compl_self,integrableOn_univ] using (integrableOn_union.mpr ⟨hnear,hfar⟩)

/-- The integral is absolutely convergent for continuous heights of arbitrary
growth, in particular for unbounded limiting wedges. -/
theorem integrable_renormalizedStream {g : ℝ → ℝ} (hg : Continuous g) (z : ℂ) :
    Integrable (fun ζ => stripSource g ζ * kernelBracket z ζ) := by
  apply (integrable_kernelBracket z).norm.mono'
    ((measurable_stripSource hg).mul (measurable_kernelBracket z)).aestronglyMeasurable
  filter_upwards with ζ
  rw [Pi.mul_apply,norm_mul, Real.norm_eq_abs (stripSource g ζ)]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_stripSource_le _ _)

/-- Pointwise graph convergence to a continuous graph gives convergence of
the renormalized stream at every fixed observation point. -/
theorem renormalizedStream_tendsto {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hg : Continuous g) (hf : ∀ n, Continuous (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (c : ℝ) (z : ℂ) :
    Tendsto (fun n => renormalizedStream c (f n) z) atTop (𝓝 (renormalizedStream c g z)) := by
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (fun ζ => ‖kernelBracket z ζ‖)
    (fun n => ((measurable_stripSource (hf n)).mul (measurable_kernelBracket z)).aestronglyMeasurable)
  · exact (integrable_kernelBracket z).norm
  · intro n
    filter_upwards with ζ
    rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs (stripSource _ ζ)]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_stripSource_le _ _)
  · filter_upwards [Proof.ae_eventually_indicator_below hg.measurable hlim] with ζ hζ
    apply tendsto_const_nhds.congr'
    filter_upwards [hζ] with n hn
    simp only [Pi.mul_apply,stripSource,hn]

end Muskat.Two
