module

public import Muskat.Analysis.GreenIdentity
public import Muskat.Analysis.WeakAlgebra

@[expose] public section

/-! # The Dirichlet form on compactly supported C¹ tests -/

set_option autoImplicit false
set_option maxHeartbeats 600000
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric ContinuousLinearMap
open scoped ContDiff Laplacian Topology Pointwise Convolution

namespace Muskat.Proof

/-- The Euclidean dot product of two spatial differentials in the basis `1,I`. -/
def gradientPair (u v : ℂ → ℝ) (z : ℂ) : ℝ :=
  spatialD 1 u z * spatialD 1 v z + spatialD Complex.I u z * spatialD Complex.I v z

theorem smooth_dirichlet_identity {u g : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (hu : WeakLap univ u g)
    {φ : ℂ → ℝ} (hf : IsTestOn univ φ) : (∫ z, gradientPair u φ z) = -(∫ z, g z * φ z) := by
  have h := hu φ hf
  simp only [setIntegral_univ] at h
  have hd (e : ℂ) : Continuous (spatialD e u) := (cu.continuous_fderiv (by decide)).clm_apply continuous_const
  have ht e := spatialD_test hf e
  have h₂ e := spatialD_test (ht e) e
  have I (u v : ℂ → ℝ) (hu : Continuous u) (hv : IsTestOn univ v) : Integrable (fun z => u z * v z) :=
    (hu.mul hv.1.continuous).integrable_of_hasCompactSupport hv.2.1.mul_left
  have he (e : ℂ) : (∫ z, u z * spatialD e (spatialD e φ) z) = -(∫ z, spatialD e u z * spatialD e φ z) :=
    integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (I _ _ (hd e) (ht e)) (I _ _ cu.continuous (h₂ e))
      (I _ _ cu.continuous (ht e)) (fun z _ => cu.differentiable (by decide) z)
      (fun z _ => (ht e).1.differentiable (by simp) z)
  have lap (z : ℂ) := laplacian_eq_spatialD ((hf.1.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt (x := z))
  simp only [lap,mul_add,integral_add (I _ _ cu.continuous (h₂ 1)) (I _ _ cu.continuous (h₂ Complex.I)),he] at h
  simp only [gradientPair,integral_add (I _ _ (hd 1) (ht 1)) (I _ _ (hd Complex.I) (ht Complex.I))]
  linarith

/-- Uniform approximation of a compact C¹ test and its differential by one
smooth compact test, with a common compact support for all accuracies. -/
theorem approximate_compact_c1 {f : ℂ → ℝ} (cf : ContDiff ℝ 1 f) (hf : HasCompactSupport f) :
    ∃ K : Set ℂ, IsCompact K ∧ tsupport f ⊆ K ∧ ∀ ε > 0, ∃ φ : ℂ → ℝ, IsTestOn univ φ ∧ tsupport φ ⊆ K ∧
      ∀ z ∈ K, |φ z-f z| ≤ ε ∧ ‖fderiv ℝ φ z - fderiv ℝ f z‖ ≤ ε := by
  let B := closedBall (0 : ℂ) 1
  let K := B + tsupport f
  have hB : IsCompact B := isCompact_closedBall _ _
  have hK : IsCompact K := hB.add hf
  have zeroB : (0 : ℂ) ∈ B := mem_closedBall_self zero_le_one
  have inc (S : Set ℂ) : S ⊆ B+S := fun x hx => ⟨0, zeroB, x,hx,zero_add _⟩
  refine ⟨K,hK,inc _,fun ε hε => ?_⟩
  let W := B+K
  have hW : IsCompact W := hB.add hK
  have df := cf.continuous_fderiv (by decide)
  obtain ⟨r,hr,hf'⟩ := Metric.uniformContinuousOn_iff.mp (hW.uniformContinuousOn_of_continuous cf.continuous.continuousOn) ε hε
  obtain ⟨s,hs,hd'⟩ := Metric.uniformContinuousOn_iff.mp (hW.uniformContinuousOn_of_continuous df.continuousOn) ε hε
  let d := min 1 (min r s)
  have hδ : 0 < d := lt_min one_pos (lt_min hr hs)
  let b : ContDiffBump (0:ℂ) := ⟨d/2,d,by positivity,by linarith⟩
  let φ := b.normed volume ⋆[lsmul ℝ ℝ] f
  have hφ : ContDiff ℝ ∞ φ := b.hasCompactSupport_normed.contDiff_convolution_left _ b.contDiff_normed cf.continuous.locallyIntegrable
  have hφK : tsupport φ ⊆ K := by
    apply closure_minimal _ hK.isClosed
    apply (support_convolution_subset (lsmul ℝ ℝ)).trans
    apply add_subset_add _ subset_closure
    rw [b.support_normed_eq]
    exact ball_subset_closedBall.trans (closedBall_subset_closedBall (min_le_left _ _))
  refine ⟨φ,⟨hφ,hK.of_isClosed_subset (isClosed_tsupport _) hφK,subset_univ _⟩,hφK,fun z hz => ?_⟩
  have hzw := inc K hz
  have hw (w : ℂ) (h : w ∈ ball z b.rOut) : w ∈ W := by
    exact ⟨w-z,mem_closedBall_zero_iff.mpr ((mem_ball_iff_norm.mp h).le.trans (min_le_left _ _)),z,hz,sub_add_cancel _ _⟩
  have hi : LocallyIntegrable (b.normed volume) := b.continuous_normed.locallyIntegrable
  have hD := (hf.hasFDerivAt_convolution_right (lsmul ℝ ℝ) hi cf z).fderiv
  have he : fderiv ℝ φ z = (b.normed volume ⋆[lsmul ℝ ℝ] fderiv ℝ f) z := hD
  rw [he]
  constructor
  · exact b.dist_normed_convolution_le (g := f) (μ := volume) cf.continuous.aestronglyMeasurable (fun w h =>
      (hf' w (hw w h) z hzw ((mem_ball.mp h).trans_le ((min_le_right _ _).trans (min_le_left _ _)))).le)
  · rw [← dist_eq_norm]
    apply b.dist_normed_convolution_le (g := fderiv ℝ f) (μ := volume) df.aestronglyMeasurable
    exact (fun w h =>
      (hd' w (hw w h) z hzw ((mem_ball.mp h).trans_le ((min_le_right _ _).trans (min_le_right _ _)))).le)

theorem abs_gradientPair_le (u f : ℂ → ℝ) (z : ℂ) :
    |gradientPair u f z| ≤ 2*‖fderiv ℝ u z‖*‖fderiv ℝ f z‖ := by
  have h (g : ℂ → ℝ) (v : ℂ) (hv : ‖v‖ = 1) : |spatialD v g z| ≤ ‖fderiv ℝ g z‖ := by
    simpa [spatialD,hv] using (fderiv ℝ g z).le_opNorm v
  have hmul v (hv : ‖v‖ = 1) := mul_le_mul (h u v hv) (h f v hv) (abs_nonneg _) (norm_nonneg _)
  unfold gradientPair
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul]
  linarith [hmul 1 norm_one,hmul Complex.I Complex.norm_I]

/-- The indicator source's weak Laplacian can be tested once by parts against
any C¹ compact test, including radial weights times differences of profiles. -/
theorem weak_dirichlet_identity {u : ℂ → ℝ} {A : Set ℂ} (hA : MeasurableSet A) (cu : ContDiff ℝ 1 u)
    (hu : WeakLap univ u (A.indicator fun _ => 1)) {f : ℂ → ℝ} (cf : ContDiff ℝ 1 f) (hf : HasCompactSupport f) :
    (∫ z, gradientPair u f z) = -(∫ z, A.indicator f z) := by
  obtain ⟨K,hK,hs,approx⟩ := approximate_compact_c1 cf hf
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hr' (n) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hrl : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  choose φ hφ hk herr using fun n => approx (r n) (hr n)
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (cu.continuous_fderiv (by decide)).continuousOn
  obtain ⟨N,hN⟩ := hK.exists_bound_of_continuousOn (cf.continuous_fderiv (by decide)).continuousOn
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn cf.continuous.continuousOn
  have ct (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) (v : ℂ) : Continuous (spatialD v g) :=
    (hg.continuous_fderiv (by decide)).clm_apply continuous_const
  have cpair (g : ℂ → ℝ) (hg : ContDiff ℝ 1 g) : Continuous (gradientPair u g) :=
    ((ct u cu 1).mul (ct g hg 1)).add ((ct u cu Complex.I).mul (ct g hg Complex.I))
  have cφ (n) : ContDiff ℝ 1 (φ n) := (hφ n).1.of_le (by decide)
  have bound (n) (z : ℂ) (hz : z ∈ K) : ‖gradientPair u (φ n) z‖ ≤ 2*|M| *(|N|+1) := by
    have hb := norm_le_norm_sub_add (fderiv ℝ (φ n) z) (fderiv ℝ f z)
    have he := (herr n z hz).2
    apply (abs_gradientPair_le ..).trans
    gcongr
    · exact (hM z hz).trans (le_abs_self M)
    · linarith [hN z hz,hr' n,le_abs_self N]
  have hder (z : ℂ) (hz : z ∈ K) : Tendsto (fun n => fderiv ℝ (φ n) z) atTop (𝓝 (fderiv ℝ f z)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hrl (Iio_mem_nhds hε)] with n hn; simpa [dist_eq_norm] using ((herr n z hz).2.trans_lt hn)
  have hpair (z : ℂ) (hz : z ∈ K) : Tendsto (fun n => gradientPair u (φ n) z) atTop (𝓝 (gradientPair u f z)) := by
    have hd (v : ℂ) : Tendsto (fun n => spatialD v (φ n) z) atTop (𝓝 (spatialD v f z)) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.continuousAt.tendsto).comp (hder z hz)
    exact ((hd 1).const_mul _).add ((hd Complex.I).const_mul _)
  have hl := tendsto_integral_of_dominated_convergence (μ := volume.restrict K) (F := fun n => gradientPair u (φ n))
    (f := gradientPair u f) (fun _ => 2*|M| *(|N|+1)) (fun n => (cpair _ (cφ n)).aestronglyMeasurable)
    (integrable_const _) (fun n => by filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using bound n z hz)
    (by filter_upwards [ae_restrict_mem hK.measurableSet] with z hz using hpair z hz)
  have hright := tendsto_integral_of_dominated_convergence (μ := volume.restrict K) (F := fun n => A.indicator (φ n))
    (f := A.indicator f) (fun _ => |B|+1) (fun n => (cφ n).continuous.aestronglyMeasurable.indicator hA)
    (integrable_const _) (fun n => by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      by_cases ha : z ∈ A
      · rw [indicator_of_mem ha]
        linarith [norm_le_norm_sub_add (φ n z) (f z),show ‖φ n z-f z‖ ≤ r n from (herr n z hz).1,hB z hz,hr' n,le_abs_self B]
      · simp [ha]; positivity) (by
        filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
        by_cases ha : z ∈ A
        · simp only [indicator_of_mem ha]
          apply Metric.tendsto_nhds.mpr
          intro ε hε
          filter_upwards [hrl (Iio_mem_nhds hε)] with n hn using ((herr n z hz).1.trans_lt hn)
        · simp [ha])
  have eqL (g : ℂ → ℝ) (hg : tsupport g ⊆ K) : (∫ z in K, gradientPair u g z) = ∫ z, gradientPair u g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    have zero (v : ℂ) : spatialD v g z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hg (spatialD_tsupport_subset v g h)))
    simp [gradientPair,zero]
  have eqR (g : ℂ → ℝ) (hg : tsupport g ⊆ K) : (∫ z in K, A.indicator g z) = ∫ z, A.indicator g z := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    by_cases h : z ∈ A <;> simp [h, image_eq_zero_of_notMem_tsupport (fun H => hz (hg H))]
  rw [← eqL _ hs,← eqR _ hs]
  apply tendsto_nhds_unique hl
  apply hright.neg.congr'
  filter_upwards with n
  rw [eqL _ (hk n),eqR _ (hk n),smooth_dirichlet_identity cu hu (hφ n)]
  congr 2; funext z; by_cases h : z ∈ A <;> simp [h]

end Muskat.Proof
