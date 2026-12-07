module

public import Muskat.One.GraphReflection
public import Muskat.Analysis.PlanarFlux

@[expose] public section

/-! Classical pullback identities for the graph reflection, at smooth flank points. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate

namespace Muskat.Proof

def reflectionLinear (m : ℝ) : ℂ →L[ℝ] ℂ :=
  Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (Complex.reCLM.prod ((2*m) • Complex.reCLM - Complex.imCLM))

theorem reflectionLinear_apply (m : ℝ) (v : ℂ) :
    reflectionLinear m v = ⟨v.re,2*m*v.re-v.im⟩ := rfl

theorem graphReflection_hasFDerivAt {g : ℝ → ℝ} {w : ℂ} {m : ℝ} (hg : HasDerivAt g m w.re) :
    HasFDerivAt (graphReflection g) (reflectionLinear m) w := by
  have h₁ := (hg.comp_hasFDerivAt w Complex.reCLM.hasFDerivAt).const_mul 2
  have h₂ := Complex.reCLM.hasFDerivAt.prodMk (h₁.sub Complex.imCLM.hasFDerivAt)
  have H := Complex.equivRealProdCLM.symm.hasFDerivAt.comp w h₂
  apply H.congr_fderiv
  ext v <;> simp [reflectionLinear,Complex.equivRealProdCLM,ContinuousLinearMap.prod_apply]
  all_goals ring

theorem graphReflection_contDiffAt {g : ℝ → ℝ} {z : ℂ} {n : ℕ∞ω} (hg : ContDiffAt ℝ n g z.re) :
    ContDiffAt ℝ n (graphReflection g) z :=
  Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp z
    (Complex.reCLM.contDiff.contDiffAt.prodMk ((contDiffAt_const.mul (hg.comp z Complex.reCLM.contDiff.contDiffAt)).sub
      Complex.imCLM.contDiff.contDiffAt))

theorem reflectionLinear_bound (m : ℝ) (v : ℂ) : ‖reflectionLinear m v‖ ≤ (2+2*|m|)*‖v‖ := by
  have H := Complex.norm_le_abs_re_add_abs_im (reflectionLinear m v)
  change ‖reflectionLinear m v‖ ≤ |v.re| + |2*m*v.re-v.im| at H
  have h := abs_sub (2*m*v.re) v.im
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
  nlinarith [Complex.abs_re_le_norm v,Complex.abs_im_le_norm v,
    mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm v) (abs_nonneg m)]

theorem reflected_frame_area (m : ℝ) (w : ℂ) :
    planeArea (reflectionLinear m w) (reflectionLinear m (-Complex.I*w)) = ‖w‖^2 := by
  simp [planeArea,reflectionLinear_apply,Complex.sq_norm,Complex.normSq_apply]; ring

theorem opNorm_sq_le_gradientPair (u : ℂ → ℝ) (z : ℂ) :
    ‖fderiv ℝ u z‖^2 ≤ 2*gradientPair u u z := by
  let D := fderiv ℝ u z
  have h : ‖D‖ ≤ |D 1|+|D Complex.I| := D.opNorm_le_bound (by positivity) (fun v => by
    have H := clm_plane_coordinates D v
    rw [H,Real.norm_eq_abs]
    simp only [smul_eq_mul] at *
    calc
      _ ≤ |v.re*D 1|+|v.im*D Complex.I| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_mul,abs_mul]
        nlinarith [mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm v) (abs_nonneg (D 1)),
          mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm v) (abs_nonneg (D Complex.I))])
  change ‖D‖^2 ≤ 2*(D 1*D 1+D Complex.I*D Complex.I)
  have hh := (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ |D 1|+|D Complex.I|)).mpr h
  nlinarith [sq_abs (D 1),sq_abs (D Complex.I),sq_nonneg (|D 1|-|D Complex.I|)]

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem reflected_hasFDerivAt {w : ℂ} (hw : 0 < w.im) (hg : DifferentiableAt ℝ g (C.F (conj w)).re) :
    HasFDerivAt C.reflectedMap ((reflectionLinear (deriv g (C.F (conj w)).re)).comp
      (((ContinuousLinearMap.toSpanSingleton ℂ (deriv C.F (conj w))).restrictScalars ℝ).comp
        Complex.conjCLE.toContinuousLinearMap)) w := by
  have ha := (C.analytic (conj w) (neg_lt_zero.mpr hw)).differentiableAt.hasDerivAt
  exact (graphReflection_hasFDerivAt hg.hasDerivAt).comp w ((ha.hasFDerivAt.restrictScalars ℝ).comp w Complex.conjCLE.hasFDerivAt)

theorem reflected_contDiffAt {w : ℂ} (hw : 0 < w.im) (hg : ContDiffAt ℝ 2 g (C.F (conj w)).re) :
    ContDiffAt ℝ 2 C.reflectedMap w :=
  (graphReflection_contDiffAt hg).comp w
    (((C.analytic (conj w) (neg_lt_zero.mpr hw)).restrictScalars (𝕜 := ℝ)).contDiffAt.comp w
      Complex.conjCLE.contDiff.contDiffAt)

theorem reflected_frame {w : ℂ} (hw : 0 < w.im) (hg : DifferentiableAt ℝ g (C.F (conj w)).re) :
    let m := deriv g (C.F (conj w)).re
    let d := deriv C.F (conj w)
    fderiv ℝ C.reflectedMap w 1 = reflectionLinear m d ∧
    fderiv ℝ C.reflectedMap w Complex.I = reflectionLinear m (-Complex.I*d) := by
  rw [(C.reflected_hasFDerivAt hw hg).fderiv]
  simp [ContinuousLinearMap.toSpanSingleton_apply]

theorem reflected_jacobian {w : ℂ} (hw : 0 < w.im) (hg : DifferentiableAt ℝ g (C.F (conj w)).re) :
    chartJacobian C.reflectedMap w = ‖deriv C.F (conj w)‖^2 := by
  unfold chartJacobian
  rw [(C.reflected_frame hw hg).1,(C.reflected_frame hw hg).2,reflected_frame_area]

theorem exterior_gradient_control {w : ℂ} (hw : 0 < w.im) {L : ℝ≥0} (hg : LipschitzWith L g)
    (hdg : DifferentiableAt ℝ g (C.F (conj w)).re) {V : ℂ → ℝ}
    (hv : DifferentiableAt ℝ V (C.reflectedMap w)) :
    gradientPair (V ∘ C.reflectedMap) (V ∘ C.reflectedMap) w ≤
      (4*(2+2*(L:ℝ))^2) * (‖deriv C.F (conj w)‖^2 * gradientPair V V (C.reflectedMap w)) := by
  let m := deriv g (C.F (conj w)).re
  let d := deriv C.F (conj w)
  let Ξ := C.reflectedMap
  let P := fderiv ℝ V (Ξ w)
  let A := 2+2*(L:ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hm : |m| ≤ L := norm_deriv_le_of_lipschitz hg
  have hξ := C.reflected_frame hw hdg
  have H₁ : ‖fderiv ℝ Ξ w 1‖ ≤ A*‖d‖ :=
    hξ.1 ▸ (reflectionLinear_bound m d).trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (norm_nonneg _))
  have H₂ : ‖fderiv ℝ Ξ w Complex.I‖ ≤ A*‖d‖ := by
    rw [hξ.2]
    have h := reflectionLinear_bound m (-Complex.I*d)
    rw [norm_mul,norm_neg,Complex.norm_I,one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) (norm_nonneg _))
  have h₁ := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left H₁ (norm_nonneg _))
  have h₂ := (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left H₂ (norm_nonneg _))
  have h0 := mul_nonneg (norm_nonneg P) (mul_nonneg hA (norm_nonneg d))
  have h₁' := (sq_le_sq₀ (norm_nonneg _) h0).mpr h₁
  have h₂' := (sq_le_sq₀ (norm_nonneg _) h0).mpr h₂
  rw [Real.norm_eq_abs,sq_abs] at h₁' h₂'
  have hG := opNorm_sq_le_gradientPair V (Ξ w)
  change ‖P‖^2 ≤ _ at hG
  change _ ≤ (4*A^2)*(‖d‖^2*gradientPair V V (Ξ w))
  unfold gradientPair spatialD
  rw [fderiv_comp _ hv (C.reflected_hasFDerivAt hw hdg).differentiableAt]
  change P (fderiv ℝ Ξ w 1) * P (fderiv ℝ Ξ w 1) + P (fderiv ℝ Ξ w Complex.I)*P (fderiv ℝ Ξ w Complex.I) ≤ _
  change _ ≤ (4*A^2)*(‖d‖^2*gradientPair V V (Ξ w))
  nlinarith only [h₁',h₂',mul_le_mul_of_nonneg_left hG (mul_nonneg (sq_nonneg A) (sq_nonneg ‖d‖))]

end CornerChart
end Muskat.Proof
