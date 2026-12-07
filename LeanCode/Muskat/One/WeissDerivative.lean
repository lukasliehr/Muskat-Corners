module

public import Muskat.One.WeissEnergy

@[expose] public section

/-! # The rescaled Weiss first variation -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

abbrev K : Set ℂ := closedBall 0 1

/-- The actual source of a rescaled slice, expressed in unscaled coordinates. -/
def scaledSource {L : ℝ≥0} (P : GraphObstacle L) (s : ℝ) (z : ℂ) := density (below P.current \ below P.initial) (s • z)

theorem scaledSource_eq {L : ℝ≥0} (P : GraphObstacle L) {s : ℝ} (hs : 0 < s) :
    scaledSource P s = density (below (rescaleGraph P.current 0 s) \ below (rescaleGraph P.initial 0 s)) := by
  funext z
  have he : z ∈ below (rescaleGraph P.current 0 s) \ below (rescaleGraph P.initial 0 s) ↔
      s • z ∈ below P.current \ below P.initial := by
    simpa [scalePoint] using (and_congr (below_rescaleGraph (g := P.current) 0 hs z) (not_congr (below_rescaleGraph (g := P.initial) 0 hs z)))
  by_cases h : s • z ∈ below P.current \ below P.initial
  · simp only [scaledSource,density,indicator_of_mem h,indicator_of_mem (he.mpr h)]
  · simp only [scaledSource,density,indicator_of_notMem h,indicator_of_notMem (he.not.mpr h)]

theorem scaledSource_measurable {L : ℝ≥0} (P : GraphObstacle L) (s : ℝ) : Measurable (scaledSource P s) :=
  (measurable_const.indicator ((isOpen_below P.current_lipschitz.continuous).measurableSet.diff
    (isOpen_below P.initial_lipschitz.continuous).measurableSet)).comp (continuous_id.const_smul s).measurable

theorem abs_density_le_one (A : Set ℂ) (z : ℂ) : |density A z| ≤ 1 := by
  by_cases h : z ∈ A <;> simp [density,h]

theorem source_stable {L : ℝ≥0} (P : GraphObstacle L) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ z : ℂ, (fun s => scaledSource P s z) =ᶠ[𝓝 r] (fun _ => scaledSource P r z) := by
  have H (g : ℝ → ℝ) (hg : Continuous g) : ∀ᵐ z : ℂ, ∀ᶠ s in 𝓝 r, s • z ∈ below g ↔ r • z ∈ below g := by
    have hc : Continuous (rescaleGraph g 0 r) := by unfold rescaleGraph; fun_prop
    have hn : ∀ᵐ z : ℂ, z.im ≠ rescaleGraph g 0 r z.re := by simpa [ae_iff] using volume_graph_zero hc.measurable
    filter_upwards [hn] with z hz
    have hneq : (r • z).im ≠ g (r • z).re := by
      intro h; apply hz
      simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul] at h
      simp [rescaleGraph,← h,hr.ne']
    have c1 : Continuous (fun s : ℝ => (s • z).im) := by fun_prop
    have c2 : Continuous (fun s : ℝ => g (s • z).re) := by fun_prop
    rcases lt_or_gt_of_ne hneq with h | h
    · filter_upwards [(isOpen_lt c1 c2).mem_nhds h] with s hs using iff_of_true hs h
    · filter_upwards [(isOpen_lt c2 c1).mem_nhds h] with s hs
      change (s • z).im < g (s • z).re ↔ (r • z).im < g (r • z).re
      exact iff_of_false (not_lt.mpr (le_of_lt (show g (s • z).re < (s • z).im from hs))) (not_lt.mpr h.le)
  filter_upwards [H P.current P.current_lipschitz.continuous,H P.initial P.initial_lipschitz.continuous] with z hg hi
  filter_upwards [hg,hi] with s hs ht
  have eq : s • z ∈ below P.current \ below P.initial ↔ r • z ∈ below P.current \ below P.initial := and_congr hs (not_congr ht)
  by_cases h : r • z ∈ below P.current \ below P.initial
  · simp only [scaledSource,density,indicator_of_mem h,indicator_of_mem (eq.mpr h)]
  · simp only [scaledSource,density,indicator_of_notMem h,indicator_of_notMem (eq.not.mpr h)]

theorem scaledDefect_joint {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) :
    ContinuousOn (fun p : ℝ × ℂ => radialDefect (rescaleField u 0 p.1) p.2) (Ioi 0 ×ˢ univ) := by
  have he : EqOn (fun p : ℝ × ℂ => radialDefect (rescaleField u 0 p.1) p.2)
      (fun p => fderiv ℝ u (p.1 • p.2) p.2 / p.1 - 2 * (u (p.1 • p.2)/p.1^2)) (Ioi 0 ×ˢ univ) := by
    intro p hp
    change spatialD p.2 (rescaleField u 0 p.1) p.2 - _ = _
    rw [spatialD_rescaleField (cu.differentiable (by decide)) _ hp.1]
    simp [scalePoint,spatialD,rescaleField]
  apply ContinuousOn.congr _ he
  have hd := cu.continuous_fderiv (by decide)
  have hs : ∀ p ∈ Ioi (0:ℝ) ×ˢ (univ : Set ℂ), p.1 ≠ 0 := fun p hp => (show 0 < p.1 from hp.1).ne'
  exact ((((hd.comp (continuous_fst.smul continuous_snd)).clm_apply continuous_snd).continuousOn.div continuous_fst.continuousOn hs)).sub
    (continuousOn_const.mul ((cu.continuous.comp (continuous_fst.smul continuous_snd)).continuousOn.div
      (continuous_fst.pow 2).continuousOn (fun p hp => pow_ne_zero _ (hs p hp))))

/-- Differentiation at every positive radius. The first term is a nonnegative
square; the second measures discrepancy between the reference cone and the
actual source. -/
theorem weiss_scale_derivative {L : ℝ≥0} (P : GraphObstacle L) {A : Set ℂ} (hA : MeasurableSet A)
    {r : ℝ} (hr : 0 < r) : let u := fun s => rescaleField P.u 0 s
    HasDerivAt (fun s => weissEnergy A (u s))
      (∫ z in K, (radialDefect (u r) z/r)*(
        2*diskWeight z*(density A z - scaledSource P r z) + 8*diskFactor z*radialDefect (u r) z)) r := by
  intro u
  let d (s : ℝ) := radialDefect (u s)
  let F (s : ℝ) (z : ℂ) := (u s z - u r z)/(s-r) * (diskWeight z*(2*density A z - scaledSource P r z - scaledSource P s z)
    + 4*diskFactor z*(d r z+d s z))
  let V := Icc (r/2) (2*r)
  have VS : V ⊆ Ioi 0 := fun s hs => (half_pos hr).trans_le hs.1
  have hVr : r ∈ V := ⟨half_le_self hr.le,by linarith⟩
  have hv : V ∈ 𝓝[≠] r := mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds (half_lt_self hr) (by linarith))
  have hcs (s : ℝ) (hs : 0 < s) : ContDiff ℝ 1 (u s) := (P.rescale 0 hs).smooth
  have hmeas (s : ℝ) (hs : 0 < s) : Measurable (F s) := by
    have mA : Measurable (density A) := measurable_const.indicator hA
    have mB := scaledSource_measurable P r
    have mC := scaledSource_measurable P s
    have mus := (hcs s hs).continuous.measurable
    have mur := (hcs r hr).continuous.measurable
    have mds : Measurable (d s) := (radialDefect_continuous (hcs s hs)).measurable
    have mdr : Measurable (d r) := (radialDefect_continuous (hcs r hr)).measurable
    have mw := diskWeight_smooth.continuous.measurable
    have mf := diskFactor_continuous.measurable
    unfold F
    fun_prop
  have hD (s : ℝ) (hs : 0 < s) (z : ℂ) : HasDerivAt (fun q => u q z) (d s z/s) s :=
    scale_derivative (P.smooth.differentiable (by decide)) hs z
  have hK := isCompact_closedBall (0:ℂ) 1
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have hc : ContinuousOn (fun p : ℝ × ℂ => d p.1 p.2) (V ×ˢ K) :=
    (scaledDefect_joint P.smooth).mono (prod_mono VS (subset_univ _))
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  have Hb (s : ℝ) (hs : s ∈ V) (z : ℂ) (hz : z ∈ K) : |d s z| ≤ |M| :=
    (hM (s,z) ⟨hs,hz⟩).trans (le_abs_self M)
  have bound (s : ℝ) (hs : s ∈ V) (z : ℂ) (hz : z ∈ K) : |F s z| ≤ (2*|M|/r)*(4+8*|M|) := by
    have hg (b : ℝ) (hb : b ∈ V) : ‖deriv (fun q => u q z) b‖ ≤ 2*|M|/r := by
      rw [(hD b (VS hb) z).deriv,Real.norm_eq_abs,abs_div,abs_of_pos (show 0 < b from VS hb)]
      apply (div_le_div_iff₀ (VS hb) hr).mpr
      nlinarith [mul_le_mul_of_nonneg_right (Hb b hb z hz) hr.le,mul_le_mul_of_nonneg_left hb.1 (abs_nonneg M)]
    have H := Convex.norm_image_sub_le_of_norm_deriv_le (fun b hb => (hD b (VS hb) z).differentiableAt)
      hg (convex_Icc ..) hVr hs
    have hh : |(u s z-u r z)/(s-r)| ≤ 2*|M|/r := by
      by_cases h : s = r
      · simp [h]; positivity
      · rw [abs_div,div_le_iff₀ (abs_pos.mpr (sub_ne_zero.mpr h))]; exact H
    have hdensity : |2*density A z-scaledSource P r z-scaledSource P s z| ≤ 4 := by
      unfold scaledSource
      have H₁ := abs_density_le_one A z
      have H₂ := abs_density_le_one (below P.current \ below P.initial) (r • z)
      have H₃ := abs_density_le_one (below P.current \ below P.initial) (s • z)
      exact abs_le.mpr ⟨by linarith [((abs_le.mp H₁).1),((abs_le.mp H₂).2),((abs_le.mp H₃).2)],by linarith [((abs_le.mp H₁).2),((abs_le.mp H₂).1),((abs_le.mp H₃).1)]⟩
    have H₁ : |diskWeight z| ≤ 1 := by unfold diskWeight; rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_le_sq₀ (diskFactor_nonneg z) zero_le_one |>.mpr (diskFactor_le_one z)]
    have H₂ : |d r z+d s z| ≤ 2*|M| := (abs_add_le ..).trans (by linarith [Hb r hVr z hz,Hb s hs z hz])
    have H₃ : |diskWeight z*(2*density A z-scaledSource P r z-scaledSource P s z)| ≤ 4 := by rw [abs_mul]; nlinarith only [mul_le_mul H₁ hdensity (abs_nonneg _) zero_le_one]
    have H₄ : |4*diskFactor z*(d r z+d s z)| ≤ 8*|M| := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg (by norm_num) (diskFactor_nonneg z))]
      nlinarith only [mul_le_mul (diskFactor_le_one z) H₂ (abs_nonneg _) zero_le_one]
    unfold F
    rw [abs_mul]
    exact mul_le_mul hh ((abs_add_le ..).trans (by linarith only [H₃,H₄])) (abs_nonneg _) (by positivity)
  apply hasDerivAt_iff_tendsto_slope.mpr
  have htend := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K) (l := 𝓝[≠] r)
    (F := F) (f := fun z => (d r z/r)*(2*diskWeight z*(density A z-scaledSource P r z)+8*diskFactor z*d r z))
    (fun _ => (2*|M|/r)*(4+8*|M|)) (by filter_upwards [hv] with s hs using (hmeas s (VS hs)).aestronglyMeasurable)
    (by filter_upwards [hv] with s hs; filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using bound s hs z hz)
    (integrable_const _) (by
      filter_upwards [ae_restrict_of_ae (s := K) (source_stable P hr)] with z hz
      have hd' : Tendsto (fun s => d s z) (𝓝[≠] r) (𝓝 (d r z)) := by
        have cp := (scaledDefect_joint P.smooth).continuousAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (r,z) ∈ Ioi 0 ×ˢ (univ : Set ℂ) from ⟨hr,mem_univ _⟩))
        exact (cp.tendsto.comp (tendsto_id.prodMk_nhds tendsto_const_nhds)).mono_left nhdsWithin_le_nhds
      have hsl := hasDerivAt_iff_tendsto_slope.mp (hD r hr z)
      have cn (v : ℝ) : Tendsto (fun _ : ℝ => v) (𝓝[≠] r) (𝓝 v) := tendsto_const_nhds
      have hdens : Tendsto (fun s => scaledSource P s z) (𝓝[≠] r) (𝓝 (scaledSource P r z)) :=
        (cn _).congr' (hz.symm.filter_mono nhdsWithin_le_nhds)
      have ha := (((cn (2*density A z-scaledSource P r z)).sub hdens).const_mul (diskWeight z)).add
        (((cn (d r z)).add hd').const_mul (4*diskFactor z))
      have hf := hsl.mul ha
      rw [show 2*diskWeight z*(density A z-scaledSource P r z)+8*diskFactor z*d r z =
        diskWeight z*(2*density A z-scaledSource P r z-scaledSource P r z)+4*diskFactor z*(d r z+d r z) by ring]
      simpa only [slope_def_field,F] using hf)
  apply htend.congr'
  filter_upwards [hv] with s hs
  have H := weiss_difference hA ((isOpen_below (P.rescale 0 hr).current_lipschitz.continuous).measurableSet.diff
    (isOpen_below (P.rescale 0 hr).initial_lipschitz.continuous).measurableSet)
    ((isOpen_below (P.rescale 0 (VS hs)).current_lipschitz.continuous).measurableSet.diff
    (isOpen_below (P.rescale 0 (VS hs)).initial_lipschitz.continuous).measurableSet) (hcs r hr) (hcs s (VS hs))
    (P.rescale 0 hr).poisson (P.rescale 0 (VS hs)).poisson
  change weissEnergy A (u s) - weissEnergy A (u r) = ∫ z in K, (u s z-u r z)*
    (diskWeight z*(2*density A z-density (below (rescaleGraph P.current 0 r) \ below (rescaleGraph P.initial 0 r)) z -
      density (below (rescaleGraph P.current 0 s) \ below (rescaleGraph P.initial 0 s)) z)+4*diskFactor z*(d r z+d s z)) at H
  rw [← scaledSource_eq P hr,← scaledSource_eq P (VS hs)] at H
  rw [slope_def_field,H,← integral_div]
  unfold F
  congr 1; funext z; ring

end Muskat.Proof
