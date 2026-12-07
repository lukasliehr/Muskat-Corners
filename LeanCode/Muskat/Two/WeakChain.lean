module

public import Muskat.Two.ConformalPhase
public import Muskat.Two.TransmissionLimit
public import Muskat.Analysis.PlanarFlux

@[expose] public section

/-! Composition of a continuous planar H¹ map with a smooth scalar
target function, with the actual weak gradient on every compact set. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

def chainGradient (h : ℂ → ℝ) (F : ℂ → ℂ) (D E : ℂ → ℂ) (z : ℂ) :=
  spatialD 1 h (F z) • D z + spatialD Complex.I h (F z) • E z

theorem locallyUniform_of_joint {f : ℕ → ℂ → ℝ} {w : ℂ → ℝ} (cw : Continuous w)
    (h : ∀ z, Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (w z))) :
    TendstoLocallyUniformly f w atTop := by
  apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
  intro z
  exact (((cw.tendsto z).comp tendsto_snd).prodMk_nhds (h z)).mono_right (nhds_le_uniformity _)

theorem smoothed_locallyUniformly {f : ℂ → ℝ} (hf : Continuous f) : TendstoLocallyUniformly (smoothed f) f atTop :=
  locallyUniform_of_joint hf (smoothed_joint hf)

theorem compact_mul_field_memLp {K : Set ℂ} (hK : IsCompact K) {D : ℂ → ℂ} (hD : MemLp D 2 (volume.restrict K))
    {k : ℂ → ℝ} (hk : Continuous k) : MemLp (fun z => k z • D z) 2 (volume.restrict K) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hk.continuousOn
  apply (memLp_top_of_bound hk.aestronglyMeasurable C _).smul hD
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz using hC z hz

/-- Weak chain rule for a C¹ scalar function of a continuous locally H¹
coordinate pair. No global derivative bounds on the outer function are needed. -/
theorem weakChain {F : ℂ → ℂ} (cf : Continuous F) {D E : ℂ → ℂ}
    (hu : WeakSpatialGradient (fun z => (F z).re) D) (hv : WeakSpatialGradient (fun z => (F z).im) E)
    {h : ℂ → ℝ} (ch : ContDiff ℝ 1 h) : WeakSpatialGradient (h ∘ F) (chainGradient h F D E) := by
  let u := fun z => (F z).re
  let v := fun z => (F z).im
  let f (n : ℕ) (z : ℂ) : ℂ := ⟨smoothed u n z,smoothed v n z⟩
  have cu : Continuous u := Complex.continuous_re.comp cf
  have cv : Continuous v := Complex.continuous_im.comp cf
  have su (n) := smoothed_smooth (cu.locallyIntegrable (μ := volume)) n
  have sv (n) := smoothed_smooth (cv.locallyIntegrable (μ := volume)) n
  let L := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)
  have sf (n) : ContDiff ℝ ∞ (f n) := L.contDiff.comp ((su n).prodMk (sv n))
  have dh (e : ℂ) : Continuous (spatialD e h) := (ch.continuous_fderiv (by decide)).clm_apply continuous_const
  have fj (z) : Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)) :=
    (L.continuous.tendsto _).comp ((smoothed_joint cu z).prodMk_nhds (smoothed_joint cv z))
  let G := chainGradient h F D E
  have hg (K : Set ℂ) (hK : IsCompact K) : MemLp G 2 (volume.restrict K) :=
    (compact_mul_field_memLp hK (hu.1 K hK).2 ((dh 1).comp cf)).add
      (compact_mul_field_memLp hK (hv.1 K hK).2 ((dh Complex.I).comp cf))
  refine ⟨fun K hK => ⟨compact_memLp_of_continuous (ch.continuous.comp cf) hK,hg K hK⟩,?_⟩
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  let μ := (volume : Measure ℂ).restrict K
  have H (e : ℂ) (A : ℂ →L[ℝ] ℝ)
      (hd₁ : ∀ n, spatialD e (smoothed u n) = smoothed (fun z => A (D z)) n)
      (hd₂ : ∀ n, spatialD e (smoothed v n) = smoothed (fun z => A (E z)) n) :
      (∫ z, (h ∘ F) z*spatialD e φ z) = -(∫ z, A (G z)*φ z) := by
    have hside {w : ℂ → ℝ} {d : ℂ → ℂ} (hd : ∀ K : Set ℂ, IsCompact K → MemLp d 2 (volume.restrict K))
        {e' : ℂ} (hpart : ∀ n, spatialD e (smoothed w n) = smoothed (fun z => A (d z)) n) :
        Tendsto (fun n => ∫ z in K, spatialD e (smoothed w n) z * (spatialD e' h (f n z) * φ z)) atTop
          (𝓝 (∫ z in K, A (d z)*(spatialD e' h (F z)*φ z))) := by
      let g (n : ℕ) (z : ℂ) := spatialD e' h (f n z)*φ z
      let g' (z : ℂ) := spatialD e' h (F z)*φ z
      have lim := locallyUniform_of_joint (f := g) (w := g') (((dh e').comp cf).mul hφ.1.continuous) (fun z =>
        (((dh e').tendsto _).comp (fj z)).mul ((hφ.1.continuous.tendsto z).comp tendsto_snd))
      have hf := mollifier_SquareLimit (fun K hK => (hd K hK).continuousLinearMap_comp A) hK
      have hh := locallyUniform_square_test (fun n => ((dh e').comp (sf n).continuous |>.mul hφ.1.continuous))
        (((dh e').comp cf).mul hφ.1.continuous) lim hK
      simp only [hpart]
      exact local_square_pair_tendsto hf.seq_mem hh.seq_mem hf.lim_mem hh.lim_mem hf.tendsto hh.tendsto
    have H₁ := hside (e' := 1) (fun K hK => (hu.1 K hK).2) hd₁
    have H₂ := hside (e' := Complex.I) (fun K hK => (hv.1 K hK).2) hd₂
    have hts := spatialD_test hφ e
    have hL := locallyUniform_square_test (fun n => ch.continuous.comp (sf n).continuous) (ch.continuous.comp cf)
      (locallyUniform_of_joint (ch.continuous.comp cf) (fun z => (ch.continuous.tendsto _).comp (fj z))) hK
    have hφe := compact_memLp_of_continuous hts.1.continuous hK
    have H₀ := local_square_pair_tendsto hL.seq_mem (fun _ => hφe) hL.lim_mem hφe hL.tendsto (by simp)
    have hfull (v : ℂ → ℝ) (j : ℂ → ℝ) (hj : tsupport j ⊆ K) : (∫ z in K,v z*j z) = ∫ z,v z*j z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [image_eq_zero_of_notMem_tsupport (fun h => hz (hj h)),mul_zero]
    have hder (n z) : spatialD e (h ∘ f n) z = spatialD 1 h (f n z)*spatialD e (smoothed u n) z +
        spatialD Complex.I h (f n z)*spatialD e (smoothed v n) z := by
      have hd := L.hasFDerivAt.comp z ((su n |>.differentiable (by simp) z |>.hasFDerivAt).prodMk
        (sv n |>.differentiable (by simp) z |>.hasFDerivAt))
      change HasFDerivAt (f n) _ z at hd
      rw [spatialD,fderiv_comp _ (ch.differentiable (by decide) _) hd.differentiableAt,comp_apply,hd.fderiv,clm_plane_coordinates]
      change _ • _+_ • _ = _
      simp only [L,comp_apply,prod_apply,smul_eq_mul,spatialD]
      change (fderiv ℝ (smoothed u n) z e)*(fderiv ℝ h (f n z) 1) + (fderiv ℝ (smoothed v n) z e)*(fderiv ℝ h (f n z) Complex.I) = _
      ring
    have smooth (n) : ContDiff ℝ 1 (h ∘ f n) := ch.comp ((sf n).of_le (by decide))
    have byParts (n) : (∫ z in K, (h ∘ f n) z*spatialD e φ z) = -((∫ z in K,spatialD e (smoothed u n) z*(spatialD 1 h (f n z)*φ z))+
        (∫ z in K,spatialD e (smoothed v n) z*(spatialD Complex.I h (f n z)*φ z))) := by
      have hd' := ((smooth n).continuous_fderiv (by decide)).clm_apply (continuous_const (y := e))
      have H := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := (volume : Measure ℂ))
        ((hd'.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
        (((smooth n).continuous.mul hts.1.continuous).integrable_of_hasCompactSupport hts.2.1.mul_left)
        (((smooth n).continuous.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
        (fun z _ => (smooth n).differentiable (by decide) z) (fun z _ => hφ.1.differentiable (by simp) z)
      have hi (w : ℂ → ℝ) (sw : ContDiff ℝ ∞ w) (a : ℂ) : IntegrableOn (fun z => spatialD e w z*(spatialD a h (f n z)*φ z)) K := by
        have cd : Continuous (spatialD e w) := (sw.continuous_fderiv (by simp)).clm_apply continuous_const
        exact (cd.mul (((dh a).comp (sf n).continuous).mul hφ.1.continuous)).continuousOn.integrableOn_compact hK
      rw [hfull _ _ (spatialD_tsupport_subset e φ),← integral_add (hi _ (su n) 1) (hi _ (sv n) Complex.I)]
      have heq (z : ℂ) : spatialD e (smoothed u n) z*(spatialD 1 h (f n z)*φ z)+spatialD e (smoothed v n) z*(spatialD Complex.I h (f n z)*φ z) =
          spatialD e (h ∘ f n) z*φ z := by rw [hder]; ring
      change _ = -(∫ z in K,spatialD e (smoothed u n) z*(spatialD 1 h (f n z)*φ z)+spatialD e (smoothed v n) z*(spatialD Complex.I h (f n z)*φ z))
      simp_rw [heq]
      rw [hfull _ φ subset_rfl]
      exact H
    have H₃ := tendsto_nhds_unique H₀ (((H₁.add H₂).neg).congr (fun n => (byParts n).symm))
    rw [← hfull _ _ (spatialD_tsupport_subset e φ),← hfull _ φ subset_rfl]
    have hterms (d : ℂ → ℂ) (hd : MemLp d 2 μ) (e' : ℂ) : IntegrableOn (fun z => A (d z)*(spatialD e' h (F z)*φ z)) K :=
      (hd.continuousLinearMap_comp A).integrable_mul (compact_memLp_of_continuous (((dh e').comp cf).mul hφ.1.continuous) hK)
    rw [← integral_add (hterms D (hu.1 K hK).2 1) (hterms E (hv.1 K hK).2 Complex.I)] at H₃
    apply H₃.trans
    congr 1
    apply setIntegral_congr_fun hK.measurableSet
    intro z _
    simp only [G,chainGradient,map_add,map_smul,smul_eq_mul]
    ring
  exact ⟨H 1 Complex.reCLM (fun n => (hu.mollified_partials n).1) (fun n => (hv.mollified_partials n).1),
    H Complex.I Complex.imCLM (fun n => (hu.mollified_partials n).2) (fun n => (hv.mollified_partials n).2)⟩

end Muskat.Two
