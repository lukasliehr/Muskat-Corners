module

public import Muskat.One.WeissDerivative

@[expose] public section

/-! # Continuity and stationary values of the weighted Weiss energy -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The nonnegative part of the logarithmic scale derivative. -/
def weissDissipation (u : ℂ → ℝ) : ℝ := ∫ z in closedBall 0 1, 8*diskFactor z*(radialDefect u z)^2

theorem weissDissipation_nonneg (u : ℂ → ℝ) : 0 ≤ weissDissipation u :=
  integral_nonneg (fun z => mul_nonneg (mul_nonneg (by norm_num) (diskFactor_nonneg z)) (sq_nonneg _))

/-- Uniform compact domination for the field and the space differential. -/
theorem compact_limit_bound {E F : Type*} [NormedAddCommGroup E] [ProperSpace E] [NormedAddCommGroup F]
    {f : ℕ → E → F} {g : E → F} (cg : Continuous g) (ht : TendstoLocallyUniformly f g atTop)
    {K : Set E} (hK : IsCompact K) : ∃ M > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ‖f n x‖ ≤ M := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn cg.continuousOn
  refine ⟨|C|+1,by positivity,?_⟩
  have h := (tendstoLocallyUniformly_iff_forall_isCompact.mp ht K hK)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with n hn x hx
  have H := hn x hx
  rw [dist_eq_norm,norm_sub_rev] at H
  linarith [norm_le_norm_sub_add (f n x) (g x),hC x hx, le_abs_self C]

theorem loc_eval' {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F] {f : ℕ → E → F} {g : E → F}
    (h : TendstoLocallyUniformly f g atTop) (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ x)

/-- The Weiss energy and dissipation are continuous under local C¹ convergence. -/
theorem weiss_values_tendsto {A : Set ℂ} (hA : MeasurableSet A) {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (cu : ∀ n, ContDiff ℝ 1 (u n)) (cv : ContDiff ℝ 1 v) (hu : TendstoLocallyUniformly u v atTop)
    (hd : TendstoLocallyUniformly (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop) :
    Tendsto (fun n => weissEnergy A (u n)) atTop (𝓝 (weissEnergy A v)) ∧
      Tendsto (fun n => weissDissipation (u n)) atTop (𝓝 (weissDissipation v)) := by
  let K := closedBall (0:ℂ) 1
  have hK := isCompact_closedBall (0:ℂ) 1
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]; exact hK.measure_lt_top⟩
  obtain ⟨B,hB,hBn⟩ := compact_limit_bound cv.continuous hu hK
  obtain ⟨C,hC,hCn⟩ := compact_limit_bound (cv.continuous_fderiv (by decide)) hd hK
  have D (f : ℂ → ℝ) (cf : ContDiff ℝ 1 f) (w : ℂ) : Continuous (spatialD w f) :=
    (cf.continuous_fderiv (by decide)).clm_apply continuous_const
  have Hd (z w : ℂ) : Tendsto (fun n => spatialD w (u n) z) atTop (𝓝 (spatialD w v z)) :=
    ((ContinuousLinearMap.apply ℝ ℝ w).continuous.continuousAt).tendsto.comp (loc_eval' hd z)
  have Hp (z : ℂ) : Tendsto (fun n => gradientPair (u n) (u n) z) atTop (𝓝 (gradientPair v v z)) :=
    ((Hd z 1).mul (Hd z 1)).add ((Hd z Complex.I).mul (Hd z Complex.I))
  have HR (z : ℂ) : Tendsto (fun n => radialDefect (u n) z) atTop (𝓝 (radialDefect v z)) :=
    (Hd z z).sub ((loc_eval' hu z).const_mul 2)
  have HA : Measurable (density A) := measurable_const.indicator hA
  have eM (n : ℕ) : Measurable (weissDensity A (u n)) := by
    have du (w : ℂ) := (D (u n) (cu n) w).measurable
    have mu := (cu n).continuous.measurable
    have mW := diskWeight_smooth.continuous.measurable
    have mF := diskFactor_continuous.measurable
    unfold weissDensity gradientPair
    fun_prop
  have factor (z : ℂ) : |diskFactor z| ≤ 1 := by rw [abs_of_nonneg (diskFactor_nonneg z)]; exact diskFactor_le_one z
  have wB (z : ℂ) : |diskWeight z| ≤ 1 := by
    simp only [diskWeight, abs_pow]; simpa using (sq_le_sq₀ (abs_nonneg _) zero_le_one).mpr (factor z)
  constructor
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1*(2*C*C+2*1*B)+8*1*B^2)
      (Eventually.of_forall fun n => (eM n).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · filter_upwards [hBn,hCn] with n hn hc
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hb : |u n z| ≤ B := hn z hz
      have hg := abs_gradientPair_le (u n) (u n) z
      have hG : |gradientPair (u n) (u n) z| ≤ 2*C*C := hg.trans (by gcongr <;> exact hc z hz)
      have hi : |density A z| ≤ 1 := by by_cases h : z ∈ A <;> simp [density,h]
      unfold weissDensity
      rw [Real.norm_eq_abs]
      apply (abs_sub ..).trans
      rw [abs_mul,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<8)]
      gcongr
      · exact wB z
      · apply (abs_add_le ..).trans
        rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
        gcongr
      · exact factor z
    · filter_upwards with z
      exact (((Hp z).add ((loc_eval' hu z).const_mul (2*density A z))).const_mul (diskWeight z)).sub
        (((loc_eval' hu z).pow 2).const_mul (8*diskFactor z))
  · refine tendsto_integral_filter_of_dominated_convergence (fun _ => 8*1*(C+2*B)^2)
      (Eventually.of_forall fun n => (((continuous_const.mul diskFactor_continuous).mul
        ((radialDefect_continuous (cu n)).pow 2)).aestronglyMeasurable)) ?_ (integrable_const _) ?_
    · filter_upwards [hBn,hCn] with n hn hc
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hb : |u n z| ≤ B := hn z hz
      have hdu := (fderiv ℝ (u n) z).le_opNorm z
      have hD' : |fderiv ℝ (u n) z z| ≤ C := hdu.trans (by simpa using mul_le_mul (hc z hz) (mem_closedBall_zero_iff.mp hz) (norm_nonneg _) hC.le)
      have hQ : |radialDefect (u n) z| ≤ C+2*B := (abs_sub ..).trans (by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<8)]
      gcongr; exact factor z
    · filter_upwards with z using ((HR z).pow 2).const_mul (8*diskFactor z)

/-- Vanishing dissipation forces the Euler equation on the entire open unit disk. -/
theorem euler_on_ball_of_zero {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (h0 : weissDissipation u = 0) :
    ∀ z ∈ ball 0 1, radialDefect u z = 0 := by
  let f (z : ℂ) := 8*diskFactor z*(radialDefect u z)^2
  have cf : Continuous f := (continuous_const.mul diskFactor_continuous).mul ((radialDefect_continuous cu).pow 2)
  have hm := integral_eq_zero_iff_of_nonneg (μ := volume.restrict (closedBall (0:ℂ) 1))
    (f := f) (fun z => mul_nonneg (mul_nonneg (by norm_num) (diskFactor_nonneg z)) (sq_nonneg _))
    (cf.continuousOn.integrableOn_compact (isCompact_closedBall _ _))
  have h := hm.mp h0
  have h' : ∀ᵐ z ∂volume.restrict (ball (0:ℂ) 1), f z = 0 := ae_mono (Measure.restrict_mono ball_subset_closedBall le_rfl) h
  have he := Measure.eqOn_open_of_ae_eq h' isOpen_ball cf.continuousOn continuousOn_const
  intro z hz
  have H := he hz
  change 8*diskFactor z*(radialDefect u z)^2 = 0 at H
  exact sq_eq_zero_iff.mp ((mul_eq_zero.mp H).resolve_left (mul_pos (by norm_num) (diskFactor_pos hz)).ne')

end Muskat.Proof
