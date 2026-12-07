module

public import Muskat.Two.StreamPrimitive
public import Muskat.Two.LocalLimit

@[expose] public section

/-! Reconstruction and normalization of a global local-H¹ stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace Muskat.Two

theorem compact_memLp_of_continuous {u : ℂ → ℝ} (hu : Continuous u) {K : Set ℂ} (hK : IsCompact K) :
    MemLp u 2 (volume.restrict K) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hu.continuousOn
  apply MemLp.of_bound hu.aestronglyMeasurable C
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz using hC z hz

theorem localPairing_tendsto {f : ℕ → ℂ → ℝ} {g φ : ℂ → ℝ} (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hf : ∀ n, MemLp (f n) 2 (volume.restrict (tsupport φ)))
    (hg : MemLp g 2 (volume.restrict (tsupport φ)))
    (ht : Tendsto (fun n => ∫ z in tsupport φ, (f n z-g z)^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z, f n z*φ z) atTop (𝓝 (∫ z, g z*φ z)) := by
  let K := tsupport φ
  let μ := (volume : Measure ℂ).restrict K
  let V (n) : Lp ℝ 2 μ := (hf n).toLp (f n)
  let W : Lp ℝ 2 μ := hg.toLp g
  let A : Lp ℝ 2 μ := (compact_memLp_of_continuous hφ hc).toLp φ
  have he (n) : (∫ z in tsupport φ, (f n z-g z)^2) = dist (V n) W^2 := (toLp2_dist_sq (hf _) hg).symm
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp ht
  simp only [he,Function.comp_def,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] at h
  have hv := tendsto_iff_dist_tendsto_zero.mpr h
  have hinner : Tendsto (fun n => inner ℝ (V n) A) atTop (𝓝 (inner ℝ W A)) := hv.inner tendsto_const_nhds
  have hx {u : ℂ → ℝ} (hu : MemLp u 2 μ) : inner ℝ (hu.toLp u) A = ∫ z, u z*φ z := by
    rw [L2.inner_def]
    have hset : (∫ z, u z*φ z ∂μ) = ∫ z, u z*φ z := by
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
    rw [← hset]
    apply integral_congr_ae
    filter_upwards [hu.coeFn_toLp,(compact_memLp_of_continuous hφ hc).coeFn_toLp] with z hz hφz
    change inner ℝ ((hu.toLp u) z) (((compact_memLp_of_continuous hφ hc).toLp φ) z) = _
    rw [hz,hφz,Real.inner_apply]
  simpa only [V,W,hx] using hinner

theorem streamForm_difference_bound (v₁ v₂ w₁ w₂ : ℂ → ℝ) (z : ℂ) :
    ‖streamForm v₁ v₂ z-streamForm w₁ w₂ z‖^2 ≤
      2*((v₁ z-w₁ z)^2+(v₂ z-w₂ z)^2) := by
  have he : streamForm v₁ v₂ z-streamForm w₁ w₂ z =
      (v₂ z-w₂ z) • Complex.reCLM - (v₁ z-w₁ z) • Complex.imCLM := by
    ext x; simp [streamForm]; ring
  rw [he]
  have h := norm_sub_le ((v₂ z-w₂ z) • Complex.reCLM) ((v₁ z-w₁ z) • Complex.imCLM)
  simp only [norm_smul,Real.norm_eq_abs,Complex.reCLM_norm,Complex.imCLM_norm,mul_one] at h
  have hs := mul_self_le_mul_self (norm_nonneg _) h
  nlinarith [sq_abs (v₁ z-w₁ z),sq_abs (v₂ z-w₂ z),sq_nonneg (|v₁ z-w₁ z|-|v₂ z-w₂ z|)]

theorem mean_sub {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) (c : ℂ) {R : ℝ} :
    diskMean (u-v) c R = diskMean u c R-diskMean v c R := by
  have hi := hu.continuousOn.integrableOn_compact (μ := (volume : Measure ℂ)) (isCompact_closedBall c R)
  have hj := hv.continuousOn.integrableOn_compact (μ := (volume : Measure ℂ)) (isCompact_closedBall c R)
  simp only [diskMean,Pi.sub_apply,integral_sub hi hj,sub_div]

/-- Weak planar Poincaré lemma for arbitrary locally square-integrable,
divergence-free vector fields, normalized by a fixed unit-disk mean. -/
theorem streamPrimitive_of_div (u : ℂ → ℂ)
    (hu : ∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K)) (hdiv : DivergenceFree u) :
    ∃ w : ℂ → ℝ, WeakSpatialGradient w (fun z => ⟨(u z).im,-(u z).re⟩) ∧ diskMean w 0 1 = 0 := by
  let a := fun z => (u z).re
  let b := fun z => (u z).im
  have hA (K : Set ℂ) (h : IsCompact K) : MemLp a 2 (volume.restrict K) :=
    (hu K h).continuousLinearMap_comp Complex.reCLM
  have hB (K : Set ℂ) (h : IsCompact K) : MemLp b 2 (volume.restrict K) :=
    (hu K h).continuousLinearMap_comp Complex.imCLM
  let a' := smoothed a
  let b' := smoothed b
  have ca (n) : Continuous (a' n) := (smoothed_smooth (locallyIntegrable_of_compact_memLp hA) n).continuous
  have cb (n) : Continuous (b' n) := (smoothed_smooth (locallyIntegrable_of_compact_memLp hB) n).continuous
  choose v hv hD hmean using fun n => mollifiedStreamPrimitive_of_div u hu hdiv n
  let K (k : ℕ) := closedBall (0:ℂ) (k+1:ℝ)
  have hk (k : ℕ) : IsCompact (K k) := isCompact_closedBall _ _
  have hv' (n k : ℕ) : MemLp (v n) 2 (volume.restrict (K k)) := compact_memLp_of_continuous (hv n).continuous (hk k)
  have hdiff {u : ℂ → ℝ} {u' : ℕ → ℂ → ℝ} (hk' : ∀ k, MemLp u 2 (volume.restrict (K k)))
      (hc : ∀ n, Continuous (u' n)) (k : ℕ)
      (hδ : Tendsto (fun n => ∫ z in K k, (u' n z-u z)^2) atTop (𝓝 0)) :
      Tendsto (fun nm : ℕ × ℕ => ∫ z in K k, (u' nm.1 z-u' nm.2 z)^2) atTop (𝓝 0) := by
    have hi (n) := ((compact_memLp_of_continuous (hc n) (hk k)).sub (hk' k)).integrable_sq
    have hfst : Tendsto (Prod.fst : ℕ × ℕ → ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_fst
    have hsnd : Tendsto (Prod.snd : ℕ × ℕ → ℕ) atTop atTop := by rw [← prod_atTop_atTop_eq]; exact tendsto_snd
    have hlim := ((hδ.comp hfst).add (hδ.comp hsnd)).const_mul 2
    apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (.of_forall fun nm => ?_) (by simpa only [Function.comp_def,zero_add,mul_zero] using hlim)
    have h₀ (n) : IntegrableOn (fun z => (u' n z-u z)^2) (K k) := hi n
    rw [← integral_add (h₀ nm.1) (h₀ nm.2),← integral_const_mul]
    apply integral_mono (((compact_memLp_of_continuous (hc _) (hk k)).sub
      (compact_memLp_of_continuous (hc _) (hk k))).integrable_sq) (((h₀ _).add (h₀ _)).const_mul 2)
    intro z
    dsimp only [Pi.sub_apply,Pi.add_apply]
    nlinarith [sq_nonneg ((u' nm.1 z-u z)+(u' nm.2 z-u z))]
  have hcauchy (k : ℕ) : Tendsto (fun nm : ℕ × ℕ => ∫ z in K k, (v nm.1 z-v nm.2 z)^2) atTop (𝓝 0) := by
    have h1 := hdiff (fun k => hA _ (hk k)) ca k (mollifier_local_square hA (hk k))
    have h2 := hdiff (fun k => hB _ (hk k)) cb k (mollifier_local_square hB (hk k))
    let R : ℝ := k+1
    let C : ℝ := (2+2*R^2)*(16*R^2)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hh := ((h1.add h2).const_mul 2).const_mul C
    apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
      (.of_forall fun nm => ?_) (by simpa only [zero_add,mul_zero] using hh)
    let W := v nm.1-v nm.2
    have cw : ContDiff ℝ 1 W := (hv nm.1).sub (hv nm.2)
    have hm : diskMean W 0 1 = 0 := by rw [mean_sub (hv _).continuous (hv _).continuous,hmean,hmean,sub_zero]
    have hR : 1 ≤ R := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) k]
    apply (diskPoincare_fixedMean cw hm hR).trans
    change C*(∫ z in K k, ‖fderiv ℝ W z‖^2) ≤ C*_
    apply mul_le_mul_of_nonneg_left _ hC
    have hi {u u' : ℂ → ℝ} (hu : Continuous u) (hu' : Continuous u') :
        IntegrableOn (fun z => (u z-u' z)^2) (K k) := ((hu.sub hu').pow 2).continuousOn.integrableOn_compact (hk k)
    rw [← integral_add (hi (ca _) (ca _)) (hi (cb _) (cb _)),← integral_const_mul]
    apply integral_mono (((cw.continuous_fderiv (by decide)).norm.pow 2).continuousOn.integrableOn_compact (hk k))
      (((hi (ca _) (ca _)).add (hi (cb _) (cb _))).const_mul 2)
    intro z
    dsimp only [W,Pi.pow_apply,Pi.sub_apply,Pi.add_apply]
    rw [fderiv_sub ((hv _).differentiable (by decide) _) ((hv _).differentiable (by decide) _),hD,hD]
    exact streamForm_difference_bound .. 
  obtain ⟨w,hw,hl⟩ := diskCauchy_glue hv' hcauchy
  refine ⟨w,⟨?_,?_⟩,?_⟩
  · intro K hK'
    refine ⟨hw K hK',?_⟩
    let T : ℂ →L[ℝ] ℂ := -Complex.I • (ContinuousLinearMap.id ℝ ℂ)
    have he (z : ℂ) : T z = ⟨z.im,-z.re⟩ := by apply Complex.ext <;> simp [T,Complex.mul_re,Complex.mul_im]
    exact ((hu _ hK').continuousLinearMap_comp T).ae_eq (.of_forall fun z => he _)
  · intro φ hφ
    have hV (e : ℂ) := localPairing_tendsto (spatialD_test hφ e).1.continuous (spatialD_test hφ e).2.1
      (fun n => compact_memLp_of_continuous (hv n).continuous (spatialD_test hφ e).2.1)
      (hw _ (spatialD_test hφ e).2.1) (hl _ (spatialD_test hφ e).2.1)
    have ha := localPairing_tendsto hφ.1.continuous hφ.2.1
      (fun n => compact_memLp_of_continuous (ca n) hφ.2.1) (hA _ hφ.2.1) (mollifier_local_square hA hφ.2.1)
    have hb := localPairing_tendsto hφ.1.continuous hφ.2.1
      (fun n => compact_memLp_of_continuous (cb n) hφ.2.1) (hB _ hφ.2.1) (mollifier_local_square hB hφ.2.1)
    have hparts (n) (e : ℂ) : (∫ z, v n z*spatialD e φ z) = -(∫ z, streamForm (a' n) (b' n) z e*φ z) := by
      have hd' := spatialD_test hφ e
      have hcont : Continuous (spatialD e (v n)) := ((hv n).continuous_fderiv (by decide)).clm_apply continuous_const
      have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := v n) (g := φ) (v := e)
        (μ := volume) ((hcont.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
        (((hv n).continuous.mul hd'.1.continuous).integrable_of_hasCompactSupport hd'.2.1.mul_left)
        (((hv n).continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
        (fun z _ => (hv n).differentiable (by decide) z) (fun z _ => hφ.1.differentiable (by simp) z)
      simpa only [spatialD,hD] using H
    constructor
    · apply tendsto_nhds_unique (hV 1)
      apply hb.neg.congr
      intro n
      simpa [streamForm] using (hparts n 1).symm
    · simp only [neg_mul,integral_neg,neg_neg]
      apply tendsto_nhds_unique (hV Complex.I)
      apply ha.congr
      intro n
      simpa [streamForm,integral_neg] using (hparts n Complex.I).symm
  · let B := closedBall (0:ℂ) 1
    let μ := (volume : Measure ℂ).restrict B
    letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    have hp : 0 < μ.real univ := by simp [μ,B,measureReal_def,Real.pi_pos]
    have hconv := hl B (isCompact_closedBall _ _)
    have hmean' (n) : (∫ z, v n z ∂μ) = 0 := by
      have hh := hmean n
      change (∫ z, v n z ∂μ)/volume.real B = 0 at hh
      exact (div_eq_zero_iff.mp hh).resolve_right (by simp [B,measureReal_def,Real.pi_ne_zero])
    have hW := hw B (isCompact_closedBall _ _)
    have hc (n : ℕ) : (∫ z, w z ∂μ)^2 ≤ μ.real univ * ∫ z, (v n z-w z)^2 ∂μ := by
      have hN : MemLp (v n) 2 μ := compact_memLp_of_continuous (hv n).continuous (isCompact_closedBall _ _)
      have hh := finiteMeasure_cauchy hp ((hN.sub hW).integrable (by norm_num)) (hN.sub hW).integrable_sq
      simpa only [Pi.sub_apply,integral_sub (hN.integrable (by norm_num)) (hW.integrable (by norm_num)),
        hmean',zero_sub,neg_sq] using hh
    have hh := le_of_tendsto_of_tendsto' (tendsto_const_nhds (x := (∫ z, w z ∂μ)^2))
      (hconv.const_mul (μ.real univ)) hc
    rw [mul_zero] at hh
    have hz : (∫ z, w z ∂μ) = 0 := by nlinarith
    change (∫ z,w z ∂μ)/volume.real B = _
    rw [hz,zero_div]

/-- Application of the weak Poincaré lemma to the supplied Darcy velocity. -/
theorem streamPrimitive {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I) :
    ∃ w : ℂ → ℝ, WeakSpatialGradient w (fun z => ⟨(S.u t z).im,-(S.u t z).re⟩) ∧ diskMean w 0 1 = 0 := by
  obtain ⟨_,hK,_⟩ := S.darcy t ht
  exact streamPrimitive_of_div (S.u t) (fun K h => (hK K h).2) (fun _ h => divergenceComponents S ht h)

end Muskat.Two
