module

public import Mathlib

@[expose] public section

/-! The one-dimensional energy inequalities used on exterior slices and angular sectors. -/

noncomputable section

open Set Metric Filter Function Real MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem ac_comp_lipschitzOn {f G : ℝ → ℝ} {a b : ℝ} {s : Set ℝ} {L : ℝ≥0}
    (hf : AbsolutelyContinuousOnInterval f a b) (hG : LipschitzOnWith L G s) (hm : MapsTo f (uIcc a b) s) :
    AbsolutelyContinuousOnInterval (G ∘ f) a b := by
  apply (absolutelyContinuousOnInterval_iff _ _ _).mpr
  intro ε hε
  have hL : 0 < (L:ℝ)+1 := by positivity
  obtain ⟨δ,hδ,H⟩ := (absolutelyContinuousOnInterval_iff _ _ _).mp hf (ε/(L+1)) (div_pos hε hL)
  refine ⟨δ,hδ,fun E hE hs => ?_⟩
  have h := H E hE hs
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, L * dist (f (E.2 i).1) (f (E.2 i).2) := Finset.sum_le_sum
      (fun i hi => hG.dist_le_mul _ (hm (hE.1 _ hi).1) _ (hm (hE.1 _ hi).2))
    _ = L * ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) := (Finset.mul_sum _ _ _).symm
    _ < ε := by
      have hh := (lt_div_iff₀ hL).mp h
      have hn : 0 ≤ ∑ i ∈ Finset.range E.1, dist (f (E.2 i).1) (f (E.2 i).2) :=
        Finset.sum_nonneg (fun _ _ => dist_nonneg)
      linarith

/-- Slicing the physical exterior gives a cost of 4/3 times the initial
trace to the power 3/2, even for an absolutely continuous, non-smooth slice. -/
theorem exterior_slice_cost {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hn : ∀ x ∈ Icc a b, 0 ≤ f x)
    (hzero : f b = 0) (hE : IntegrableOn (fun x => (deriv f x)^2) (Icc a b)) :
    (4/3)*f a^(3/2 : ℝ) ≤ ∫ x in Icc a b, (deriv f x)^2 + f x := by
  let G (t : ℝ) := (4/3)*t^(3/2 : ℝ)
  have hc : ContinuousOn f (Icc a b) := uIcc_of_le hab ▸ hf.continuousOn
  obtain ⟨M,hM⟩ := isCompact_Icc.bddAbove_image hc
  have hG : ContDiff ℝ 1 G := contDiff_const.mul (Real.contDiff_rpow_const_of_le (n := 1) (p := 3/2) (by norm_num))
  obtain ⟨K,hK⟩ := hG.contDiffOn.exists_lipschitzOnWith (by decide) (convex_Icc 0 M) isCompact_Icc
  have HA := ac_comp_lipschitzOn hf hK (show MapsTo f (uIcc a b) (Icc 0 M) from fun x hx => by
    rw [uIcc_of_le hab] at hx; exact ⟨hn _ hx,hM (mem_image_of_mem _ hx)⟩)
  have HD := HA.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc] at HD
  have Hneg : (∫ x in Icc a b,-deriv (G ∘ f) x) = G (f a) := by
    rw [integral_neg,HD,Function.comp_apply,Function.comp_apply,hzero]
    simp [G,Real.zero_rpow (by norm_num : (3/2 : ℝ) ≠ 0)]
  rw [show (4/3)*f a^(3/2 : ℝ) = G (f a) from rfl,← Hneg]
  have hi : IntegrableOn (fun t => -deriv (G ∘ f) t) (Icc a b) :=
    ((integrableOn_Icc_iff_integrableOn_Ioc).mpr HA.intervalIntegrable_deriv.1).neg
  apply setIntegral_mono_ae_restrict hi (hE.add (hc.integrableOn_compact isCompact_Icc))
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hf.ae_differentiableAt] with x hx hd
  rw [uIcc_of_le hab] at hd
  have HD' : HasDerivAt (G ∘ f) ((4/3)*(deriv f x * (3/2) * (f x)^(1/2 : ℝ))) x := by
    have H := ((hd hx).hasDerivAt.rpow_const (p := (3/2 : ℝ)) (Or.inr (by norm_num))).const_mul (4/3 : ℝ)
    simpa only [G,Function.comp_def,show (3/2 : ℝ)-1 = 1/2 by norm_num] using H
  rw [HD'.deriv,← Real.sqrt_eq_rpow]
  have HH := Real.sq_sqrt (hn _ hx)
  change -((4/3)*(deriv f x*(3/2)*√(f x))) ≤ (deriv f x)^2+f x
  nlinarith [sq_nonneg (deriv f x+√(f x))]

/-- Angular Poincaré inequality from a zero endpoint, with the interval length
squared as the constant. -/
theorem angular_slice_poincare {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hzero : f b = 0)
    (hE : IntegrableOn (fun x => (deriv f x)^2) (Icc a b)) :
    (∫ x in Icc a b,f x^2) ≤ (b-a)^2 * (∫ x in Icc a b,(deriv f x)^2) := by
  let E := ∫ x in Icc a b,(deriv f x)^2
  have hEn : 0 ≤ E := integral_nonneg (fun x => sq_nonneg (deriv f x))
  have hpt (t : ℝ) (ht : t ∈ Icc a b) : f t^2 ≤ (b-a)*E := by
    rcases ht.2.lt_or_eq with htb | rfl
    · have hft := hf.mono (show uIcc t b ⊆ uIcc a b by rw [uIcc_of_le htb.le,uIcc_of_le hab]; exact Icc_subset_Icc ht.1 le_rfl)
      have hd := hft.integral_deriv_eq_sub
      rw [intervalIntegral.integral_of_le htb.le,← integral_Icc_eq_integral_Ioc,hzero,zero_sub] at hd
      let m := (f t)/(b-t)
      have hiD : IntegrableOn (deriv f) (Icc t b) :=
        (integrableOn_Icc_iff_integrableOn_Ioc).mpr hft.intervalIntegrable_deriv.1
      have hs := Icc_subset_Icc ht.1 (le_refl b)
      have hiE := hE.mono_set hs
      have hI₀ : IntegrableOn (fun _ : ℝ => m^2) (Icc t b) volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
      have H := integral_nonneg (μ := volume.restrict (Icc t b)) (f := fun x => (deriv f x+m)^2) (fun x => sq_nonneg _)
      simp_rw [show ∀ x : ℝ, (deriv f x+m)^2=((deriv f x)^2+2*m*deriv f x)+m^2 from fun x => by ring] at H
      have hiM : IntegrableOn (fun x => 2*m*deriv f x) (Icc t b) volume := hiD.const_mul _
      have hiEM : IntegrableOn (fun x => (deriv f x)^2+2*m*deriv f x) (Icc t b) volume := hiE.add hiM
      rw [integral_add hiEM hI₀,integral_add hiE hiM,integral_const_mul,hd,setIntegral_const,measureReal_def,
        Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr htb.le),smul_eq_mul] at H
      have hm : m*(b-t)=f t := div_mul_cancel₀ _ (sub_pos.mpr htb).ne'
      rw [← hm] at H ⊢
      have hsmall := setIntegral_mono_set hE (ae_of_all _ (fun x => sq_nonneg (deriv f x))) hs.eventuallyLE
      have HE : (m*(b-t))^2 ≤ (b-t)*(∫ x in Icc t b,(deriv f x)^2) := by
        nlinarith only [mul_nonneg H (sub_pos.mpr htb).le]
      have h' := mul_le_mul_of_nonneg_left hsmall (sub_pos.mpr htb).le
      change ∫ x in Icc t b,(deriv f x)^2 ≤ E at hsmall
      exact HE.trans (h'.trans (mul_le_mul_of_nonneg_right (by linarith [ht.1] : b-t ≤ b-a) hEn))
    · rw [hzero,zero_pow (by decide : 2 ≠ 0)]; exact mul_nonneg (sub_nonneg.mpr hab) hEn
  have hc : ContinuousOn f (Icc a b) := uIcc_of_le hab ▸ hf.continuousOn
  have hi₀ : IntegrableOn (fun _ : ℝ => (b-a)*E) (Icc a b) volume := integrableOn_const isCompact_Icc.measure_lt_top.ne
  have H := setIntegral_mono_on ((hc.pow 2).integrableOn_compact isCompact_Icc) hi₀ measurableSet_Icc hpt
  rw [setIntegral_const,measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab),smul_eq_mul] at H
  change _ ≤ (b-a)^2*E
  exact H.trans_eq (by ring)

end Muskat.Proof
