import Muskat.Analysis.FluxMoment
import Muskat.One.ShellWeights
import Muskat.One.Gradient
import Muskat.One.RayFormula

/-! Compact pressure-shell flux bounds. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof

private theorem young_flux {a b w A l y : ℝ} (hA : 0 < A) (hl : 0 < l) (hy : 0 < y)
    (hh : a^2 ≤ A*w) :
    (1/y)*(a*b) ≤ (l/y^2)*w + (A/l)*b^2 := by
  field_simp
  apply le_of_mul_le_mul_left (a := A) _ hA
  nlinarith only [sq_nonneg (l*a-A*y*b),sq_nonneg (A*y*b),sq_nonneg (l*a),
    mul_le_mul_of_nonneg_left hh (sq_nonneg l)]

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

private def inset (s x : ℝ) : ℂ := ⟨x,-s⟩

private theorem continuous_inset : Continuous (uncurry inset) :=
  Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk continuous_fst.neg)

private theorem line_deriv {s : ℝ} (hs : 0 < s) (x : ℝ) :
    HasDerivAt (fun t : ℝ => C.F (inset t x)) (-Complex.I*deriv C.F (inset s x)) s := by
  have he (t : ℝ) : inset t x = (x : ℂ) - (t : ℂ)*Complex.I := by apply Complex.ext <;> simp [inset]
  have hl : HasDerivAt (fun t : ℝ => inset t x) (-Complex.I) s := by
    simp only [he]
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const Complex.I).const_sub (x : ℂ)
  have hz : (inset s x).im < 0 := neg_lt_zero.mpr hs
  exact ((C.analytic _ hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
    (f := fun t => inset t x) s hl

def shellMoment (W : ℂ → ℝ) (y s : ℝ) := ∫ x in Icc y (2*y), fluxTest y x * W (C.F (inset s x))

private def fluxDensity (W : ℂ → ℝ) (y s x : ℝ) :=
  fluxTest y x * fderiv ℝ W (C.F (inset s x)) (-Complex.I*deriv C.F (inset s x))

private theorem shellMoment_continuous {W : ℂ → ℝ} (hW : Continuous W) (y : ℝ) :
    Continuous (C.shellMoment W y) := continuous_parametric_integral_of_continuous
      ((fluxTest_continuous y).comp continuous_snd |>.mul (hW.comp (C.F.continuous.comp continuous_inset))) isCompact_Icc

private theorem fluxDensity_continuous {W : ℂ → ℝ} (hW : ContDiff ℝ 1 W) (y : ℝ) :
    ContinuousOn (uncurry (C.fluxDensity W y)) (Ioi 0 ×ˢ (univ : Set ℝ)) := by
  intro z hz
  have hci := continuous_inset.continuousAt (x := z)
  have hd := (C.analytic.deriv (inset z.1 z.2) (show -z.1 < 0 from neg_lt_zero.mpr hz.1)).continuousAt
  have hf := (hW.continuous_fderiv one_ne_zero).continuousAt.comp (C.F.continuous.continuousAt.comp hci)
  have hh := hf.clm_apply ((continuousAt_const (y := -Complex.I)).mul (hd.comp (f := uncurry inset) hci))
  exact (((fluxTest_continuous y).continuousAt.comp continuous_snd.continuousAt).mul hh).continuousWithinAt

private theorem shellMoment_hasDerivAt {W : ℂ → ℝ} (hW : ContDiff ℝ 1 W) (y : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (C.shellMoment W y) (∫ x in Icc y (2*y), C.fluxDensity W y s x) s := by
  apply hasDerivAt_integral_compact_strip (f := fun s x => fluxTest y x * W (C.F (inset s x)))
    ((fluxTest_continuous y).comp continuous_snd |>.mul (hW.continuous.comp (C.F.continuous.comp continuous_inset)))
    (C.fluxDensity_continuous hW y) _ isCompact_Icc hs
  intro t ht x
  exact (((hW.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t (C.line_deriv ht x)).const_mul _

set_option maxHeartbeats 850000 in
private theorem fluxDensity_upper {W : ℂ → ℝ} (hW : ContDiff ℝ 1 W) {A : ℝ} (hA : 0 < A)
    (hgrad : ∀ z, ‖fderiv ℝ W z‖^2 ≤ A*W z) {y s l : ℝ} (hy : 0 < y) (hs : 0 < s) (hl : 0 < l) :
    (∫ x in Icc y (2*y), C.fluxDensity W y s x) ≤
      (l/y^2)*(∫ x in Icc y (2*y), W (C.F (inset s x))) +
      (A/l)*(∫ x in shell y, ‖deriv C.F (inset s x)‖^2) := by
  let J := Icc y (2*y)
  have hJ : J ⊆ shell y := fun x hx => ⟨⟨by linarith [hx.1],hx.2⟩,
    hx.1.trans (le_abs_self x)⟩
  have hv : Continuous fun x => inset s x := continuous_inset.comp (continuous_const.prodMk continuous_id)
  have hc : Continuous (fun x => W (C.F (inset s x))) := hW.continuous.comp (C.F.continuous.comp hv)
  have hd : Continuous (fun x => ‖deriv C.F (inset s x)‖^2) := continuous_iff_continuousAt.mpr
    (fun x => (((C.analytic.deriv _ (show (inset s x).im < 0 from neg_lt_zero.mpr hs)).continuousAt.comp
      (f := inset s) hv.continuousAt).norm.pow 2))
  have hdInt : IntegrableOn (fun x => ‖deriv C.F (inset s x)‖^2) (shell y) :=
    (hd.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left
  have hd1 := setIntegral_mono_set hdInt (ae_of_all _ (fun x => sq_nonneg _))
    (ae_of_all _ (fun x hx => hJ hx))
  have hf : Continuous (C.fluxDensity W y s) := (C.fluxDensity_continuous hW y).comp_continuous
    (continuous_const.prodMk continuous_id) (fun x => ⟨hs,mem_univ x⟩)
  have H := setIntegral_mono_on (μ := volume) (hf.continuousOn.integrableOn_compact (isCompact_Icc (a := y) (b := 2*y)))
    (((hc.const_mul (l/y^2)).add (hd.const_mul (A/l))).continuousOn.integrableOn_compact isCompact_Icc)
    measurableSet_Icc (fun x _ => ?_)
  · simp only [Pi.add_apply,integral_add ((hc.const_mul _).continuousOn.integrableOn_compact isCompact_Icc)
      ((hd.const_mul _).continuousOn.integrableOn_compact isCompact_Icc),integral_const_mul] at H
    exact H.trans (add_le_add_right (mul_le_mul_of_nonneg_left hd1 (div_nonneg hA.le hl.le)) _)
  · let z := inset s x
    let x' := C.F z
    let v := -Complex.I*deriv C.F z
    have H₁ := (le_abs_self (fderiv ℝ W x' v)).trans (ContinuousLinearMap.le_opNorm (fderiv ℝ W x') v)
    have hnv : ‖v‖ = ‖deriv C.F z‖ := by simp [v]
    rw [hnv] at H₁
    have H₂ := mul_le_mul_of_nonneg_left H₁ (fluxTest_nonneg hy x)
    have H₃ := mul_le_mul_of_nonneg_right (fluxTest_le hy x)
      (mul_nonneg (norm_nonneg (fderiv ℝ W x')) (norm_nonneg (deriv C.F z)))
    exact (H₂.trans H₃).trans (young_flux hA hl hy (hgrad x'))

/-- The upper bound for the limiting normal flux uses interior derivatives only. -/
theorem shellMoment_test_upper {W : ℂ → ℝ} (hW : ContDiff ℝ 1 W) {A : ℝ} (hA : 0 < A)
    (hgrad : ∀ z, ‖fderiv ℝ W z‖^2 ≤ A*W z) {y B l k : ℝ} (hy : 0 < y) (hl : 0 < l)
    (hshell : ∀ᶠ s in 𝓝[>] (0 : ℝ), (∫ x in shell y, ‖deriv C.F (⟨x,-s⟩ : ℂ)‖^2) ≤ B)
    (hlower : ∀ s > 0, s ≤ y → k ≤ (C.shellMoment W y s-C.shellMoment W y 0)/s) :
    k ≤ (l/y^2)*(∫ x in Icc y (2*y),W (C.F x)) + A/l*B := by
  have H := frequently_derivative_ge_of_slope_ge (C.shellMoment_continuous hW.continuous y)
    (fun t ht => C.shellMoment_hasDerivAt hW y ht) hy hlower
  have H' : ∃ᶠ t in 𝓝[>] (0 : ℝ), k ≤ (l/y^2)*(∫ x in Icc y (2*y), W (C.F (inset t x))) + A/l*B :=
    (H.and_eventually (hshell.and self_mem_nhdsWithin)).mono (fun t hh =>
      (hh.1.trans (C.fluxDensity_upper hW hA hgrad hy hh.2.2 hl)).trans
        (add_le_add_right (mul_le_mul_of_nonneg_left hh.2.1 (div_nonneg hA.le hl.le)) _))
  have hc := continuous_parametric_integral_of_continuous (μ := (volume : Measure ℝ))
    (s := Icc y (2*y)) (f := fun t x => W (C.F (inset t x)))
    (hW.continuous.comp (C.F.continuous.comp continuous_inset)) isCompact_Icc
  have he (x : ℝ) : inset 0 x = (x : ℂ) := by apply Complex.ext <;> simp [inset]
  have ht := ((hc.continuousAt (x := 0)).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))).const_mul (l/y^2)
  simpa only [he] using le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds (ht.add_const (A/l*B)) H'

end CornerChart
end Muskat.Proof
