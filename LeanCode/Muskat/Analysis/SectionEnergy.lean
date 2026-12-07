module

public import Muskat.Analysis.SectorTrace
public import Muskat.Analysis.PlanarFlux

@[expose] public section

/-! Vertical energy slices and arclength change of variables for a graph. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof

def verticalMass (f : ℂ → ℝ≥0∞) (x : ℝ) := ∫⁻ t : ℝ, f ⟨x,t⟩

theorem verticalMass_total {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x : ℝ, verticalMass f x) = ∫⁻ z : ℂ, f z := by
  let E := Complex.measurableEquivRealProd
  have H := (Complex.volume_preserving_equiv_real_prod.symm E).lintegral_comp_emb E.symm.measurableEmbedding f
  change (∫⁻ z : ℝ × ℝ, f (E.symm z)) = _ at H
  rw [Measure.volume_eq_prod,lintegral_prod (fun z : ℝ × ℝ => f (E.symm z)) (hf.comp E.symm.measurable).aemeasurable] at H
  exact H

theorem lintegral_vertical_segment_le (f : ℂ → ℝ≥0∞) (p : ℂ) (s : Set ℝ) :
    (∫⁻ t in s, f (p+(t:ℂ)*Complex.I)) ≤ verticalMass f p.re := by
  apply (setLIntegral_le_lintegral _ _).trans_eq
  have he (t : ℝ) : p+(t:ℂ)*Complex.I = ⟨p.re,p.im+t⟩ := by apply Complex.ext <;> simp
  simp_rw [he]
  exact lintegral_add_left_eq_self (fun t : ℝ => f ⟨p.re,t⟩) p.im

theorem projected_trace_mass {A : Set ℝ} (hA : MeasurableSet A) {G d : ℝ → ℂ}
    (hd : ∀ᵐ u : ℝ, HasDerivAt G (d u) u) (hm : Monotone (fun u => (G u).re))
    {K : ℝ} (hK : 0 ≤ K) (hn : ∀ᵐ u : ℝ, ‖d u‖ ≤ K*(d u).re)
    {w : ℝ → ℝ≥0∞} {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    (hcost : ∀ u ∈ A, w u ≤ verticalMass f (G u).re) :
    (∫⁻ u in A, ENNReal.ofReal ‖d u‖*w u) ≤ ENNReal.ofReal K * ∫⁻ z : ℂ, f z := by
  let X (u : ℝ) := (G u).re
  let T := A ∩ {u | DifferentiableAt ℝ X u}
  have hT : MeasurableSet T := hA.inter (measurableSet_of_differentiableAt ℝ X)
  have heq : A =ᵐ[volume] T := by
    filter_upwards [hd] with u hu
    exact propext ⟨fun h => ⟨h,(Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hu).differentiableAt⟩,fun h => h.1⟩
  rw [Measure.restrict_congr_set heq]
  calc
    _ ≤ ∫⁻ u in T, ENNReal.ofReal K*(ENNReal.ofReal (deriv X u)*verticalMass f (X u)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_of_ae hn,ae_restrict_of_ae hd,self_mem_ae_restrict (μ := (volume : Measure ℝ)) hT] with u h hu hm
      have hD : HasDerivAt X (d u).re u := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hu
      rw [hD.deriv,← mul_assoc,← ENNReal.ofReal_mul hK]
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal h) (hcost u hm.1)
    _ = ENNReal.ofReal K * ∫⁻ x in X '' T, verticalMass f x := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hT
          (fun u hu => (show DifferentiableAt ℝ X u from hu.2).hasDerivAt.hasDerivWithinAt) (hm.monotoneOn T)]
    _ ≤ _ := mul_le_mul' le_rfl ((setLIntegral_le_lintegral _ _).trans_eq (verticalMass_total hf))

theorem gradientPair_nonneg (V : ℂ → ℝ) (p : ℂ) : 0 ≤ gradientPair V V p :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem gradientPair_measurable (V : ℂ → ℝ) : Measurable (gradientPair V V) :=
  ((measurable_fderiv_apply_const ℝ V 1).mul (measurable_fderiv_apply_const ℝ V 1)).add
    ((measurable_fderiv_apply_const ℝ V Complex.I).mul (measurable_fderiv_apply_const ℝ V Complex.I))

theorem physical_slice_cost {V : ℂ → ℝ} (hn : ∀ z, 0 ≤ V z) (p : ℂ) {T : ℝ} (hT : 0 < T)
    (h0 : V (p+(T:ℂ)*Complex.I) = 0)
    {K : ℝ≥0} (hlip : LipschitzOnWith K (fun t : ℝ => V (p+(t:ℂ)*Complex.I)) (Icc 0 T))
    (hD : ∀ t ∈ Ioo (0:ℝ) T, 0 < V (p+(t:ℂ)*Complex.I) → DifferentiableAt ℝ V (p+(t:ℂ)*Complex.I)) :
    ENNReal.ofReal ((V p)^(3/2:ℝ)) ≤
      ∫⁻ t in Ioo (0:ℝ) T, ENNReal.ofReal (gradientPair V V (p+(t:ℂ)*Complex.I) + V (p+(t:ℂ)*Complex.I)) := by
  let P (t : ℝ) := p+(t:ℂ)*Complex.I
  let v := V ∘ P
  have dv (t : ℝ) : HasDerivAt P Complex.I t := by
    simpa [P] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const Complex.I).const_add p
  have hl : LipschitzOnWith K v (Icc 0 T) := hlip
  have hi : IntegrableOn (fun t => (deriv v t)^2) (Ioo 0 T) := by
    apply (integrableOn_const (isBounded_Ioo (a := 0) (b := T)).measure_lt_top.ne (C := (K:ℝ)^2)).mono'
      ((measurable_deriv v).pow_const 2).aestronglyMeasurable
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with t ht
    have H := norm_deriv_le_of_lipschitzOn (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self) hl
    simpa only [Real.norm_eq_abs,abs_sq,sq_abs] using (sq_le_sq₀ (norm_nonneg _) K.coe_nonneg).mpr H
  have hcc : Icc (0:ℝ) T =ᵐ[volume] Ioo 0 T := Ioo_ae_eq_Icc.symm
  have hic : IntegrableOn (fun t => (deriv v t)^2) (Icc 0 T) := by rwa [IntegrableOn,Measure.restrict_congr_set hcc]
  have hv := (show LipschitzOnWith K v (uIcc 0 T) by rwa [uIcc_of_le hT.le]).absolutelyContinuousOnInterval
  have H := exterior_slice_cost hT.le hv (fun t _ => hn _) h0 hic
  have hInt : IntegrableOn v (Icc 0 T) := hl.continuousOn.integrableOn_compact isCompact_Icc
  have H' : ENNReal.ofReal ((V p)^(3/2:ℝ)) ≤ ENNReal.ofReal (∫ t in Icc (0:ℝ) T, (deriv v t)^2+v t) := by
    apply ENNReal.ofReal_le_ofReal
    have he : v 0 = V p := by simp [v,P]
    rw [he] at H; linarith [Real.rpow_nonneg (hn p) (3/2:ℝ)]
  have hii : IntegrableOn (fun t => (deriv v t)^2+v t) (Icc 0 T) := hic.add hInt
  rw [ofReal_integral_eq_lintegral_ofReal hii (ae_of_all _ (fun t => add_nonneg (sq_nonneg _) (hn _))),
    Measure.restrict_congr_set hcc] at H'
  apply H'.trans (setLIntegral_mono' measurableSet_Ioo _)
  intro t ht
  apply ENNReal.ofReal_le_ofReal
  change (deriv v t)^2+v t ≤ gradientPair V V (P t)+v t
  apply add_le_add_left
  rcases (hn (P t)).eq_or_lt with hz | hp
  · have hmin : IsLocalMin v t := Eventually.of_forall (fun u => (show v t = 0 from hz.symm) ▸ hn (P u))
    rw [hmin.deriv_eq_zero,zero_pow (by decide : 2 ≠ 0)]
    exact gradientPair_nonneg _ _
  · have Ht : HasDerivAt v (fderiv ℝ V (P t) Complex.I) t := (hD t ht hp).hasFDerivAt.comp_hasDerivAt t (dv t)
    rw [Ht.deriv]
    unfold gradientPair spatialD; nlinarith [sq_nonneg (fderiv ℝ V (P t) 1)]

end Muskat.Proof
