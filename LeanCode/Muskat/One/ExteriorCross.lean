module

public import Muskat.One.ExteriorArea
public import Muskat.One.BottomFlux
public import Muskat.Analysis.SectionEnergy
public import Muskat.Analysis.BoundedTest

@[expose] public section

/-! # The mixed horizontal term of the reflected weighted energy -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff ComplexConjugate
namespace Muskat.Proof

theorem exteriorWeight_derivatives {a : ℝ} (ha : 0 < a) {z : ℂ} (hx : z.re ≠ 0) :
    ContDiffAt ℝ 1 (exteriorWeight ha) z ∧
    fderiv ℝ (exteriorWeight ha) z 1 = deriv (traceCutoff a ha) z.re/z.re - traceCutoff a ha z.re/z.re^2 ∧
    fderiv ℝ (exteriorWeight ha) z Complex.I = 0 := by
  let χ := traceCutoff a ha
  have H := ((χ.contDiff.differentiable (n := 1) (by decide) z.re).hasDerivAt.div (hasDerivAt_id z.re) hx).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt
  refine ⟨((χ.contDiff.comp Complex.reCLM.contDiff).contDiffAt).div Complex.reCLM.contDiff.contDiffAt hx,?_,?_⟩
  · change fderiv ℝ (((χ : ℝ → ℝ)/id) ∘ Complex.re) z 1 = _
    rw [H.fderiv]
    change (deriv χ z.re * z.re - χ z.re*1)/z.re^2 * (1:ℂ).re = _
    simp only [Complex.one_re,mul_one]; field_simp [hx]; ring
  · change fderiv ℝ (((χ : ℝ → ℝ)/id) ∘ Complex.re) z Complex.I = _
    rw [H.fderiv]
    change _*Complex.I.re = 0
    simp

theorem exteriorWeight_derivative_sq {a : ℝ} (ha : 0 < a) :
    ∃ B ≥ 0, ∀ z : ℂ, z.re ≠ 0 →
      (fderiv ℝ (exteriorWeight ha) z 1)^2 ≤ 2*B^2+2*(exteriorWeight ha z/z.re)^2 := by
  let χ := traceCutoff a ha
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport (χ.contDiff (n := 1)) (by decide)
  refine ⟨L/a,div_nonneg L.coe_nonneg ha.le,?_⟩
  intro z hn
  have H : |deriv χ z.re/z.re| ≤ L/a := by
    rcases le_or_gt a |z.re| with hx | hx
    · rw [abs_div]; exact div_le_div₀ L.coe_nonneg (norm_deriv_le_of_lipschitz hL) ha hx
    · have hEq : (χ : ℝ → ℝ) =ᶠ[𝓝 z.re] (fun _ => 1) := by
        filter_upwards [continuous_abs.continuousAt (x := z.re) (Iio_mem_nhds (hx.trans (by linarith : a < 2*a)))] with u hu
        exact traceCutoff_one ha (le_of_lt (show |u|<2*a from hu))
      rw [hEq.deriv_eq,deriv_const,zero_div,abs_zero]; exact div_nonneg L.coe_nonneg ha.le
  have H' := (sq_le_sq₀ (abs_nonneg _) (div_nonneg L.coe_nonneg ha.le)).mpr H
  rw [sq_abs] at H'
  rw [(exteriorWeight_derivatives ha hn).2.1,show exteriorWeight ha z/z.re = traceCutoff a ha z.re/z.re^2 by
    unfold exteriorWeight; ring]
  change (deriv χ z.re/z.re-χ z.re/z.re^2)^2 ≤ _
  nlinarith only [H',sq_nonneg (deriv χ z.re/z.re+χ z.re/z.re^2)]

theorem CornerChart.fluxX_reflected_bound {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) {L : ℝ≥0}
    (hg : LipschitzWith L g) {w : ℂ} (ht : 0 < w.im) (hd : DifferentiableAt ℝ g (C.F (conj w)).re) (V : ℂ → ℝ) :
    ‖fluxX C.reflectedMap V w‖ ≤ ‖fderiv ℝ V (C.reflectedMap w)‖*((2+2*(L:ℝ))*‖deriv C.F (conj w)‖) := by
  apply ((fderiv ℝ V (C.reflectedMap w)).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul,(C.reflected_frame ht hd).2]
  have hm := norm_deriv_le_of_lipschitz hg (x₀ := (C.F (conj w)).re)
  rw [Real.norm_eq_abs] at hm
  have H := reflectionLinear_bound (deriv g (C.F (conj w)).re) (-Complex.I*deriv C.F (conj w))
  rw [norm_mul,norm_neg,Complex.norm_I,one_mul] at H
  exact H.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- Young's inequality for the cross term. The singular part of the last
term is absorbed by the vertical Poincaré estimate. -/
theorem exterior_cross_inequality {q q' x v X A P K B : ℝ} (hK : 0 < K) (hP : 0 ≤ P)
    (hflux : X^2 ≤ K*A) (hd : q'^2 ≤ 2*B^2+2*(q/x)^2) :
    (1/2:ℝ)*q^2*(A+P) ≤ q^2*(A+P)+2*q*v*q'*X +
      4*K*(B^2*v^2+(q/x)^2*v^2) := by
  have H := sq_nonneg (q*X+2*K*v*q')
  have H' := mul_le_mul_of_nonneg_left hflux (sq_nonneg q)
  have H'' := mul_le_mul_of_nonneg_left hd (show 0 ≤ 4*K^2*v^2 by positivity)
  apply (mul_le_mul_iff_right₀ (show 0 < 2*K by positivity)).mp
  nlinarith only [H,H',H'', mul_nonneg (mul_nonneg hK.le (sq_nonneg q)) hP]

end Muskat.Proof
