module

public import Muskat.Analysis.PlanarFlux

@[expose] public section

/-! Compact Green flux tests in upper parameter rectangles. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate

namespace Muskat.Proof

def upperRect (R t : ℝ) : Set ℂ := {w | -R ≤ w.re ∧ w.re ≤ R ∧ t ≤ w.im ∧ w.im ≤ R}

/-- The bottom flux is the sole boundary term for a field supported away
from the three artificial sides of an upper rectangle. -/
theorem rectangular_bottom_flux {U W : ℂ → ℝ} {R t : ℝ} (hR : 0 ≤ R) (ht : t ≤ R)
    (hu : ∀ z ∈ upperRect R t, ContDiffAt ℝ 1 U z)
    (hw : ∀ z ∈ upperRect R t, ContDiffAt ℝ 1 W z)
    (hv : (∀ s ∈ Icc t R, U ⟨R,s⟩ = 0 ∧ U ⟨-R,s⟩ = 0) ∧ (∀ s ∈ Icc (-R) R, W ⟨s,R⟩ = 0)) :
    (∫ z in upperRect R t, fderiv ℝ U z 1 + fderiv ℝ W z Complex.I) =
      -(∫ s in Icc (-R) R, W ⟨s,t⟩) := by
  let a := (-R,t)
  let b := (R,R)
  let K := Icc a b
  let Q := Complex.equivRealProdCLM.symm
  have he : Q '' K = upperRect R t := by
    ext z
    constructor
    · rintro ⟨⟨x,y⟩,hp,rfl⟩
      exact ⟨hp.1.1,hp.2.1,hp.1.2,hp.2.2⟩
    · intro hz
      exact ⟨(z.re,z.im),⟨⟨hz.1,hz.2.2.1⟩,⟨hz.2.1,hz.2.2.2⟩⟩,rfl⟩
  have hK (z : ℝ × ℝ) (hz : z ∈ K) : Q z ∈ upperRect R t :=
    he ▸ mem_image_of_mem Q hz
  have hKu (x : ℝ × ℝ) (hx : x ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2) : x ∈ K :=
    ⟨⟨hx.1.1.le,hx.2.1.le⟩,⟨hx.1.2.le,hx.2.2.le⟩⟩
  let f := U ∘ Q
  let g := W ∘ Q
  let Df (z : ℝ × ℝ) := (fderiv ℝ U (Q z)).comp Q.toContinuousLinearMap
  let Dg (z : ℝ × ℝ) := (fderiv ℝ W (Q z)).comp Q.toContinuousLinearMap
  have hdu {x : ℝ × ℝ} (hx : x ∈ K) : HasFDerivAt f (Df x) x :=
    ((hu _ (hK x hx)).differentiableAt one_ne_zero).hasFDerivAt.comp x Q.hasFDerivAt
  have hdw {x : ℝ × ℝ} (hx : x ∈ K) : HasFDerivAt g (Dg x) x :=
    ((hw _ (hK x hx)).differentiableAt one_ne_zero).hasFDerivAt.comp x Q.hasFDerivAt
  have H := integral_divergence_prod_Icc_of_hasFDerivAt_of_le f g Df Dg a b ⟨by dsimp [a,b]; linarith,ht⟩
    (fun x hx => (hdu hx).continuousAt.continuousWithinAt)
    (fun x hx => (hdw hx).continuousAt.continuousWithinAt)
    (fun x hx => hdu (hKu x hx)) (fun x hx => hdw (hKu x hx)) (by
      apply ContinuousOn.integrableOn_compact isCompact_Icc
      intro x hx
      have u' := ((hu _ (hK x hx)).continuousAt_fderiv one_ne_zero).comp Q.continuousAt
      have v' := ((hw _ (hK x hx)).continuousAt_fderiv one_ne_zero).comp Q.continuousAt
      exact ((u'.clm_apply (continuousAt_const (y := Q (1,0)))).add
        (v'.clm_apply (continuousAt_const (y := Q (0,1))))).continuousWithinAt)
  have hle : -R ≤ R := by linarith
  have hm := Complex.volume_preserving_equiv_real_prod.symm Complex.measurableEquivRealProd
  rw [← he]
  change ∫ w in Complex.measurableEquivRealProd.symm '' K, _ = _
  rw [hm.setIntegral_image_emb Complex.measurableEquivRealProd.symm.measurableEmbedding]
  have hi (x : ℝ × ℝ) : Df x (1,0)+Dg x (0,1) =
      fderiv ℝ U (Q x) 1 + fderiv ℝ W (Q x) Complex.I := rfl
  simp only [hi] at H
  change _ = (((∫ s in -R..R, W ⟨s,R⟩) - ∫ s in -R..R, W ⟨s,t⟩) +
    ∫ s in t..R, U ⟨R,s⟩) - ∫ s in t..R, U ⟨-R,s⟩ at H
  rw [intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le ht,← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc,
    ← integral_Icc_eq_integral_Ioc,← integral_Icc_eq_integral_Ioc] at H
  have hz₁ := setIntegral_eq_zero_of_forall_eq_zero (μ := volume) (t := Icc (-R) R) (f := fun s => W ⟨s,R⟩) hv.2
  have hz₂ := setIntegral_eq_zero_of_forall_eq_zero (μ := volume) (t := Icc t R) (f := fun s => U ⟨R,s⟩) (fun s hs => (hv.1 s hs).1)
  have hz₃ := setIntegral_eq_zero_of_forall_eq_zero (μ := volume) (t := Icc t R) (f := fun s => U ⟨-R,s⟩) (fun s hs => (hv.1 s hs).2)
  simp only [hz₁,hz₂,hz₃,zero_sub,add_zero,sub_zero] at H
  convert! H using 1

end Muskat.Proof
