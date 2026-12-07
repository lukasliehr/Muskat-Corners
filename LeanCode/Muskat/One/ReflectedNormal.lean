module

public import Muskat.One.ExteriorArea
public import Muskat.One.PinnedSections
public import Muskat.One.PinnedFlux

@[expose] public section

/-! Identification of the reflected cofactor flux with the inward pressure-chart normal. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof

theorem fluxY_measurable {F : ℂ → ℂ} (hF : Measurable F) (V : ℂ → ℝ) :
    Measurable (fluxY F V) := by
  have hm : Continuous (fun q : (ℂ →L[ℝ] ℝ) × ℂ => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  exact hm.measurable.comp (((measurable_fderiv ℝ V).comp hF).prodMk
    (measurable_const.mul (measurable_fderiv_apply_const ℝ F 1)))

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem reflected_normal_at {u : ℝ} {d : ℂ} {V : ℂ → ℝ}
    (hu : HasDerivAt (fun x : ℝ => C.F (x:ℂ)) d u)
    (hG : ContDiffAt ℝ 1 g (C.F u).re) (hg : Continuous g) (hV : ContDiffAt ℝ 1 V (C.F u)) :
    Tendsto (fun t : ℝ => fluxY C.reflectedMap V (⟨u,t⟩ : ℂ)) (𝓝[>] 0)
      (𝓝 (fderiv ℝ V (C.F u) (Complex.I*d))) := by
  let z (t : ℝ) : ℂ := ⟨u,t⟩
  let f := fun t : ℝ => C.F (conj (z t))
  have hz : Tendsto z (𝓝[>] 0) (𝓝 (u:ℂ)) :=
    (show Continuous z from Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
  have hh : Tendsto (fun t : ℝ => conj (z t)) (𝓝[>] 0) (𝓝 (u:ℂ)) := by
    simpa [Function.comp_def] using Complex.continuous_conj.continuousAt.tendsto.comp hz
  have hfc : Tendsto f (𝓝[>] 0) (𝓝 (C.F u)) := C.F.continuous.continuousAt.tendsto.comp hh
  have hx := Complex.continuous_re.continuousAt.tendsto.comp hfc
  have hξ : Tendsto (fun t : ℝ => C.reflectedMap (z t)) (𝓝[>] 0) (𝓝 (C.F u)) := by
    simpa only [C.reflectedMap_on_real,Function.comp_def] using (C.reflectedMap_continuous hg).continuousAt.tendsto.comp hz
  have hV' := (hV.continuousAt_fderiv one_ne_zero).tendsto.comp hξ
  have hmc : ContinuousAt (deriv g) (C.F u).re := by
    simpa only [fderiv_apply_one_eq_deriv] using (hG.continuousAt_fderiv one_ne_zero).clm_apply (continuousAt_const (y := (1:ℝ)))
  have hM := hmc.tendsto.comp hx
  have hD₀ := normal_derivative_of_boundary_derivative C.F.continuous C.analytic hu
  have he (t : ℝ) : (u:ℂ)-(t:ℂ)*Complex.I = conj (z t) := by apply Complex.ext <;> simp [z]
  simp_rw [he] at hD₀
  let m := deriv g (C.F u).re
  have hre : HasDerivAt (fun x : ℝ => (C.F x).re) d.re u := Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hu
  have him : HasDerivAt (fun x : ℝ => (C.F x).im) d.im u := Complex.imCLM.hasFDerivAt.comp_hasDerivAt u hu
  have H := ((hG.differentiableAt one_ne_zero).hasDerivAt.comp u hre)
  have heq : g ∘ (fun x : ℝ => (C.F x).re) = fun x : ℝ => (C.F x).im := funext (fun x => (C.real_boundary x).symm)
  rw [heq] at H
  have htan : d.im = m*d.re := him.unique H
  have href : reflectionLinear m d = d := by
    apply Complex.ext
    · rfl
    · change 2*m*d.re-d.im = d.im; linarith
  have HR : Continuous (fun p : ℝ × ℂ => reflectionLinear p.1 p.2) :=
    Complex.equivRealProdCLM.symm.continuous.comp ((Complex.continuous_re.comp continuous_snd).prodMk
      (((continuous_const.mul continuous_fst).mul (Complex.continuous_re.comp continuous_snd)).sub
        (Complex.continuous_im.comp continuous_snd)))
  have ht := HR.continuousAt.tendsto.comp (hM.prodMk_nhds hD₀)
  change Tendsto (fun t : ℝ => reflectionLinear (deriv g (f t).re) (deriv C.F (conj (z t)))) _
    (𝓝 (reflectionLinear m d)) at ht
  rw [href] at ht
  have hs : ∀ᶠ t : ℝ in 𝓝[>] 0, ContDiffAt ℝ 1 g (f t).re := hx.eventually (hG.eventually (by decide))
  have hF : Tendsto (fun t : ℝ => fderiv ℝ C.reflectedMap (z t) 1) (𝓝[>] 0) (𝓝 d) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),hs] with t hp hG'
    exact (C.reflected_frame (w := z t) hp (hG'.differentiableAt one_ne_zero)).1.symm
  have hc : Continuous (fun q : (ℂ →L[ℝ] ℝ) × ℂ => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  exact hc.continuousAt.tendsto.comp (hV'.prodMk_nhds (hF.const_mul Complex.I))

end CornerChart
end Muskat.Proof
