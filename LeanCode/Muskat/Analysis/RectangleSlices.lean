module

public import Muskat.Analysis.RectangleGreen
public import Muskat.Analysis.SectorTrace
public import Muskat.One.ExteriorArea

@[expose] public section

/-! # Slicing a parameter rectangle and absorbing the far-edge zero -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof

theorem upperRect_compact (R t : ℝ) : IsCompact (upperRect R t) := by
  let Q := Complex.equivRealProdCLM.symm
  have he : Q '' (Icc (-R) R ×ˢ Icc t R) = upperRect R t := by
    ext z; constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      exact ⟨ha.1,ha.2,hb.1,hb.2⟩
    · intro hz; exact ⟨(z.re,z.im),⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩,rfl⟩
  rw [← he]; exact (isCompact_Icc.prod isCompact_Icc).image Q.continuous

theorem integral_upperRect {R t : ℝ} {f : ℂ → ℝ} (hi : IntegrableOn f (upperRect R t)) :
    (∫ z in upperRect R t, f z) = ∫ x in Icc (-R) R, ∫ s in Icc t R, f ⟨x,s⟩ := by
  let Q := Complex.measurableEquivRealProd.symm
  let K := Icc (-R) R ×ˢ Icc t R
  have he : Q '' K = upperRect R t := by
    ext z; constructor
    · rintro ⟨⟨x,s⟩,⟨hx,hs⟩,rfl⟩; exact ⟨hx.1,hx.2,hs.1,hs.2⟩
    · intro hz; exact ⟨(z.re,z.im),⟨⟨hz.1,hz.2.1⟩,hz.2.2⟩,rfl⟩
  have hm := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← he,hm.setIntegral_image_emb Q.measurableEmbedding]
  rw [← he] at hi
  have hk := (hm.integrableOn_image Q.measurableEmbedding).mp hi
  change Integrable (fun z : ℝ × ℝ => f ⟨z.1,z.2⟩) (volume.restrict (Icc (-R) R ×ˢ Icc t R)) at hk
  change (∫ z : ℝ × ℝ in Icc (-R) R ×ˢ Icc t R, f ⟨z.1,z.2⟩) = _
  rw [Measure.volume_eq_prod,← Measure.prod_restrict] at hk ⊢
  exact integral_prod _ hk

/-- On a vertical line the nonzero part of the function has length at
most b|x|. Its far endpoint has value zero. -/
theorem thin_slice_poincare {f : ℝ → ℝ} {x R t b : ℝ} (ht : 0 ≤ t) (htR : t ≤ R)
    (hb : 0 ≤ b) (hb₁ : b ≤ 1) (hx : |x| ≤ R) {L : ℝ≥0}
    (hf : LipschitzOnWith L f (Icc t R)) (hzero : ∀ s ∈ Icc t R, b*|x| ≤ s → f s=0)
    (hD : IntegrableOn (fun s => deriv f s^2) (Icc t R)) :
    (∫ s in Icc t R, f s^2) ≤ (b*|x|)^2 * ∫ s in Icc t R, deriv f s^2 := by
  let A := b*|x|
  have hA : 0 ≤ A := mul_nonneg hb (abs_nonneg _)
  have hAR : A ≤ R := (mul_le_of_le_one_left (abs_nonneg _) hb₁).trans hx
  by_cases h : A < t
  · rw [setIntegral_eq_zero_of_forall_eq_zero (fun s hs => by rw [hzero s hs (h.le.trans hs.1),zero_pow (by decide : 2 ≠ 0)])]
    exact mul_nonneg (sq_nonneg _) (integral_nonneg (fun _ => sq_nonneg _))
  have htA : t ≤ A := le_of_not_gt h
  have hc : AbsolutelyContinuousOnInterval f t A := (hf.mono (show uIcc t A ⊆ Icc t R by rw [uIcc_of_le htA]; exact Icc_subset_Icc_right hAR)).absolutelyContinuousOnInterval
  have hsub : Icc t A ⊆ Icc t R := Icc_subset_Icc_right hAR
  have H := angular_slice_poincare htA hc (hzero A ⟨htA,hAR⟩ le_rfl) (hD.mono_set hsub)
  have hEq : (∫ s in Icc t R, f s^2) = ∫ s in Icc t A, f s^2 := by
    rw [← integral_indicator measurableSet_Icc,← integral_indicator measurableSet_Icc]
    apply integral_congr_ae
    filter_upwards with s
    by_cases hs : s ∈ Icc t A
    · simp [hs,hsub hs]
    · by_cases hs' : s ∈ Icc t R
      · have hAs : A ≤ s := le_of_not_gt (fun h => hs ⟨hs'.1,h.le⟩)
        simp [hs,hs',hzero s hs' hAs]
      · simp [hs,hs']
  have hi := setIntegral_mono_set hD (ae_of_all _ (fun s => sq_nonneg (deriv f s))) hsub.eventuallyLE
  rw [hEq]
  exact H.trans (mul_le_mul ((sq_le_sq₀ (sub_nonneg.mpr htA) hA).mpr (sub_le_self _ ht)) hi
    (integral_nonneg (fun _ => sq_nonneg _)) (sq_nonneg _))

end Muskat.Proof
