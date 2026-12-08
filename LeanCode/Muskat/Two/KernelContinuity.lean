import Muskat.Two.EqualStream

/-! Compact-uniform continuity of the renormalized logarithmic stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Muskat.Two

/-- Bounded, continuous version of the inverse kernel, agreeing with it
outside the unit disk. -/
private def regularKernel (z : ℂ) : ℝ := z.re / max 1 (‖z‖^2)

private theorem continuous_regularKernel : Continuous regularKernel := by
  apply Continuous.div Complex.continuous_re (continuous_const.max (continuous_norm.pow 2))
  intro z
  exact ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left ..))

private theorem regularKernel_eq {z : ℂ} (hz : 1 ≤ ‖z‖) : regularKernel z = logKernel z := by
  rw [regularKernel, max_eq_right (by nlinarith : 1 ≤ ‖z‖^2), logKernel,
    Complex.inv_re,Complex.sq_norm]

private theorem abs_regularKernel_le (z : ℂ) : |regularKernel z| ≤ 1 := by
  have hp : (0 : ℝ) < max 1 (‖z‖^2) := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  rw [regularKernel,abs_div,abs_of_pos hp,div_le_one hp]
  apply (Complex.abs_re_le_norm _).trans
  by_cases hz : 1 ≤ ‖z‖
  · exact (show ‖z‖ ≤ ‖z‖^2 by nlinarith).trans (le_max_right ..)
  · exact (le_of_not_ge hz).trans (le_max_left ..)

private def singularKernel (z : ℂ) : ℝ := logKernel z - regularKernel z

private theorem integrable_singularKernel : Integrable singularKernel := by
  let K := Metric.closedBall (0 : ℂ) 1
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
  · have hK : IsCompact K := isCompact_closedBall _ _
    have hk := locallyIntegrable_logKernel.integrableOn_isCompact hK
    exact hk.sub (continuous_regularKernel.continuousOn.integrableOn_compact hK)
  · intro ζ hζ
    by_contra hn
    have hz : 1 < ‖ζ‖ := by simpa [K] using hn
    exact hζ (by simp [singularKernel,regularKernel_eq hz.le])

/-- Translate the entire integrable singular part continuously in L¹. -/
private def translatedSingular (z : ℂ) : ℂ →₁[volume] ℝ :=
  Lp.compMeasurePreserving (fun ζ : ℂ => z-ζ) (volume.measurePreserving_sub_left z)
    (integrable_singularKernel.toL1 singularKernel)

private theorem continuous_translatedSingular : Continuous translatedSingular := by
  let m (z : ℂ) : C(ℂ,ℂ) := ⟨fun ζ => z-ζ, continuous_const.sub continuous_id⟩
  have hm : Continuous m := ContinuousMap.continuous_of_continuous_uncurry _
    (continuous_fst.sub continuous_snd)
  exact (continuous_const (y := integrable_singularKernel.toL1 singularKernel)).compMeasurePreservingLp
    hm (fun z => volume.measurePreserving_sub_left z) (by simp)

private theorem ae_translatedSingular (z : ℂ) :
    (translatedSingular z : ℂ → ℝ) =ᵐ[volume] (fun ζ => singularKernel (z-ζ)) := by
  apply (Lp.coeFn_compMeasurePreserving _ _).trans
  exact (volume.measurePreserving_sub_left z).quasiMeasurePreserving.ae_eq_comp
    integrable_singularKernel.coeFn_toL1

private def regularBracket (z ζ : ℂ) : ℝ :=
  regularKernel (z-ζ) - regularKernel (-ζ) + if 1 < ‖ζ‖ then (z / ζ^2).re else 0

private theorem bracket_decomposition (z ζ : ℂ) :
    kernelBracket z ζ = singularKernel (z-ζ) - singularKernel (-ζ) + regularBracket z ζ := by
  unfold kernelBracket singularKernel regularBracket
  ring

private theorem measurable_regularBracket (z : ℂ) : Measurable (regularBracket z) := by
  unfold regularBracket
  apply Measurable.add
  · exact (continuous_regularKernel.comp (continuous_const.sub continuous_id)).measurable.sub
      (continuous_regularKernel.comp continuous_neg).measurable
  · exact Measurable.ite ((isOpen_lt continuous_const continuous_norm).measurableSet)
      (by fun_prop) measurable_const

private theorem continuous_regularBracket (ζ : ℂ) : Continuous (fun z => regularBracket z ζ) := by
  unfold regularBracket
  have hc : Continuous (fun z : ℂ => regularKernel (z-ζ)) :=
    continuous_regularKernel.comp (continuous_id.sub continuous_const)
  by_cases h : 1 < ‖ζ‖ <;> simp only [h, if_true, if_false] <;> fun_prop

private theorem abs_regularBracket_le (z ζ : ℂ) : |regularBracket z ζ| ≤ 2+‖z‖ := by
  apply (abs_add_le ..).trans
  have hlin : |if 1 < ‖ζ‖ then (z/ζ^2).re else 0| ≤ ‖z‖ := by
    split_ifs with h
    · apply (Complex.abs_re_le_norm _).trans
      rw [norm_div,norm_pow]
      exact div_le_self (norm_nonneg _) (by nlinarith)
    · simp
  linarith [abs_sub (regularKernel (z-ζ)) (regularKernel (-ζ)),abs_regularKernel_le (z-ζ),
    abs_regularKernel_le (-ζ)]

private def bracketBound (B : ℝ) (ζ : ℂ) : ℝ :=
  (Metric.closedBall (0 : ℂ) (2*B+2)).indicator (fun _ => 2+B) ζ +
    (2*B^2) * (if 1 < ‖ζ‖ then (‖ζ‖^3)⁻¹ else 0)

private theorem integrable_bracketBound (B : ℝ) : Integrable (bracketBound B) :=
  (integrableOn_const (C := 2+B) (isCompact_closedBall (0 : ℂ) (2*B+2)).measure_lt_top.ne
    |>.integrable_indicator measurableSet_closedBall).add (integrable_cubicTail.const_mul _)

private theorem regularBracket_domination {z : ℂ} {B : ℝ} (hz : ‖z‖ ≤ B) (ζ : ℂ) :
    |regularBracket z ζ| ≤ bracketBound B ζ := by
  have hB := (norm_nonneg z).trans hz
  let K := Metric.closedBall (0 : ℂ) (2*B+2)
  by_cases hζ : ζ ∈ K
  · rw [bracketBound,indicator_of_mem hζ]
    have hn : 0 ≤ (if 1 < ‖ζ‖ then (‖ζ‖^3)⁻¹ else 0) := by split_ifs <;> positivity
    linarith [abs_regularBracket_le z ζ, mul_nonneg (by positivity : 0 ≤ 2*B^2) hn]
  · have hfar : 2*B+2 < ‖ζ‖ := by simpa [K] using hζ
    have h1 : 1 < ‖ζ‖ := by linarith
    have hd : 1 ≤ ‖z-ζ‖ := by
      have hh := norm_sub_norm_le ζ z
      rw [norm_sub_rev ζ z] at hh
      linarith
    rw [bracketBound,indicator_of_notMem hζ,zero_add,if_pos h1]
    have hreg : regularBracket z ζ = kernelBracket z ζ := by
      simp only [regularBracket,kernelBracket,regularKernel_eq hd,
        regularKernel_eq (show 1 ≤ ‖-ζ‖ by simpa using h1.le)]
    rw [hreg]
    apply (kernelBracket_tail z ζ h1 (by linarith)).trans
    rw [div_eq_mul_inv]
    gcongr

private theorem integrable_regularBracket (z : ℂ) : Integrable (regularBracket z) :=
  (integrable_bracketBound ‖z‖).mono' (measurable_regularBracket z).aestronglyMeasurable
    (.of_forall fun ζ => regularBracket_domination le_rfl ζ)

private theorem continuous_regularBracketL1 :
    Continuous (fun z => (integrable_regularBracket z).toL1 (regularBracket z)) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
  let B := ‖z‖+1
  have hB : ‖z‖ < B := by dsimp [B]; linarith
  let F (v ζ : ℂ) := dist (regularBracket v ζ) (regularBracket z ζ)
  have heq (v : ℂ) : dist ((integrable_regularBracket v).toL1 (regularBracket v))
      ((integrable_regularBracket z).toL1 (regularBracket z)) = ∫ ζ, F v ζ := by
    rw [L1.dist_eq_integral_dist]
    apply integral_congr_ae
    filter_upwards [(integrable_regularBracket v).coeFn_toL1,
      (integrable_regularBracket z).coeFn_toL1] with ζ hv hz
    exact congrArg₂ dist hv hz
  simp only [heq]
  have h := continuousAt_of_dominated (F := F) (x₀ := z) (bound := fun ζ => 2*bracketBound B ζ)
    (.of_forall fun v => ((measurable_regularBracket v).dist (measurable_regularBracket z)).aestronglyMeasurable)
    (by
      filter_upwards [continuous_norm.continuousAt.eventually_lt_const hB] with v hv
      apply Eventually.of_forall
      intro ζ
      dsimp only [F]
      rw [Real.norm_eq_abs,abs_of_nonneg dist_nonneg,Real.dist_eq]
      linarith [abs_sub (regularBracket v ζ) (regularBracket z ζ),
        regularBracket_domination hv.le ζ,regularBracket_domination hB.le ζ])
    ((integrable_bracketBound B).const_mul 2)
    (.of_forall fun ζ => (continuous_regularBracket ζ).continuousAt.dist continuousAt_const)
  simpa [F] using h.tendsto

/-- The subtracted logarithmic kernel varies continuously in L¹ of the entire
plane. This also supplies a common modulus for all graphs on compact disks. -/
theorem continuous_kernelBracketL1 :
    Continuous (fun z => (integrable_kernelBracket z).toL1 (kernelBracket z)) := by
  apply (continuous_translatedSingular.sub (continuous_const (y := translatedSingular 0))
    |>.add continuous_regularBracketL1).congr
  intro z
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (translatedSingular z - translatedSingular 0)
      ((integrable_regularBracket z).toL1 _), Lp.coeFn_sub (translatedSingular z) (translatedSingular 0),
    ae_translatedSingular z,ae_translatedSingular 0,(integrable_regularBracket z).coeFn_toL1,
    (integrable_kernelBracket z).coeFn_toL1] with ζ ha hs hz h0 hr hk
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [ha,hk,Pi.add_apply,hs,Pi.sub_apply,hz,h0,zero_sub,hr,bracket_decomposition]

/-- A common spatial modulus for every continuous graph is the L¹ distance
between the kernels, times the absolute physical coefficient. -/
theorem stream_dist_le_kernelDist {g : ℝ → ℝ} (hg : Continuous g) (c : ℝ) (z v : ℂ) :
    dist (renormalizedStream c g z) (renormalizedStream c g v) ≤
      |c| * dist ((integrable_kernelBracket z).toL1 (kernelBracket z))
        ((integrable_kernelBracket v).toL1 (kernelBracket v)) := by
  rw [Real.dist_eq,renormalizedStream,renormalizedStream,← mul_sub,abs_mul,abs_neg,
    ← integral_sub (integrable_renormalizedStream hg z) (integrable_renormalizedStream hg v)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  calc
    _ ≤ ∫ ζ, ‖stripSource g ζ * kernelBracket z ζ - stripSource g ζ * kernelBracket v ζ‖ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ ζ, dist (kernelBracket z ζ) (kernelBracket v ζ) := by
      apply integral_mono ((integrable_renormalizedStream hg z).sub (integrable_renormalizedStream hg v)).norm
        (((integrable_kernelBracket z).sub (integrable_kernelBracket v)).norm)
      intro ζ
      dsimp only [Pi.sub_apply]
      rw [← mul_sub,norm_mul,Real.norm_eq_abs (stripSource _ ζ)]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_stripSource_le _ _)
    _ = _ := by
      rw [L1.dist_eq_integral_dist]
      apply integral_congr_ae
      filter_upwards [(integrable_kernelBracket z).coeFn_toL1,(integrable_kernelBracket v).coeFn_toL1]
        with ζ hz hv
      exact congrArg₂ dist hz.symm hv.symm

/-- Uniform boundedness on each compact spatial window, with a bound
independent of the height and its Lipschitz constant. -/
theorem renormalizedStream_bounded {K : Set ℂ} (hK : IsCompact K) (c : ℝ) :
    ∃ C : ℝ, ∀ z ∈ K, ∀ g : ℝ → ℝ, Continuous g → |renormalizedStream c g z| ≤ C := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn continuous_kernelBracketL1.continuousOn
  refine ⟨|c| * C, ?_⟩
  intro z hz g hg
  have hh := stream_dist_le_kernelDist hg c z 0
  have hzero : (integrable_kernelBracket 0).toL1 (kernelBracket 0) = 0 := by
    apply Lp.ext
    filter_upwards [(integrable_kernelBracket 0).coeFn_toL1,Lp.coeFn_zero ℝ 1 volume]
      with ζ h hk
    simp only [h,hk,kernelBracket,zero_sub,sub_self,zero_div,Complex.zero_re,ite_self,add_zero,Pi.zero_apply]
  have hv : renormalizedStream c g 0 = 0 := by simp [renormalizedStream,kernelBracket]
  rw [hzero,hv,dist_zero_right,dist_zero_right] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left (hC z hz) (abs_nonneg _))

/-- The subtracted logarithmic stream converges locally uniformly in the plane
under pointwise convergence of continuous graphs. The conclusion therefore
applies to the locally uniform blowup to an unbounded wedge. -/
theorem renormalizedKernel {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ}
    (hg : Continuous g) (hf : ∀ n, Continuous (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (c : ℝ) :
    TendstoLocallyUniformly (fun n => renormalizedStream c (f n)) (renormalizedStream c g) atTop := by
  let k := fun z => (integrable_kernelBracket z).toL1 (kernelBracket z)
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε he z
  have hsmall : ∀ᶠ v in 𝓝 z, |c| * dist (k v) (k z) < ε/3 := by
    have hc : Continuous (fun v => |c| * dist (k v) (k z)) :=
      continuous_const.mul (continuous_kernelBracketL1.dist continuous_const)
    apply hc.continuousAt.eventually_lt_const
    simp [he]
  refine ⟨_,hsmall,?_⟩
  filter_upwards [Metric.tendsto_nhds.mp (renormalizedStream_tendsto hg hf hlim c z) (ε/3) (by linarith)]
    with n hn
  intro v hv
  change |c| * dist (k v) (k z) < ε/3 at hv
  have hg1 := stream_dist_le_kernelDist hg c v z
  have hf1 := stream_dist_le_kernelDist (hf n) c v z
  change _ ≤ |c| * dist (k v) (k z) at hg1 hf1
  calc
    _ ≤ dist (renormalizedStream c g v) (renormalizedStream c g z) +
          dist (renormalizedStream c g z) (renormalizedStream c (f n) z) +
          dist (renormalizedStream c (f n) z) (renormalizedStream c (f n) v) :=
      dist_triangle4 _ _ _ _
    _ < ε := by
      rw [dist_comm (renormalizedStream c g z) (renormalizedStream c (f n) z),
        dist_comm (renormalizedStream c (f n) z) (renormalizedStream c (f n) v)]
      linarith

end Muskat.Two
