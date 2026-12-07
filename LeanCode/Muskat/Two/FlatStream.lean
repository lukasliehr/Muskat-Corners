module

public import Muskat.Two.AffineCorrection

@[expose] public section

/-! A horizontal reference interface contributes zero to the corrected stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Muskat.Two

theorem logKernel_slice (z : ℂ) (x y : ℝ) :
    logKernel (z-⟨x,y⟩) = (z.re-x)/((z.re-x)^2+(z.im-y)^2) := by
  simp [logKernel,Complex.inv_re,Complex.normSq_apply,pow_two]

/-- The antiderivative of the difference of the two kernels has zero limit
at both horizontal infinities. -/
theorem logRatio_limit (z : ℂ) (y : ℝ) {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hn : ∀ᶠ x in l, x ≠ 0) :
    Tendsto (fun x : ℝ =>
      Real.log ((x^2 + y^2) / ((z.re-x)^2 + (z.im-y)^2)) / 2) l (𝓝 0) := by
  let Q (u : ℝ) := (1+(y*u)^2)/((z.re*u-1)^2+((z.im-y)*u)^2)
  have hc : ContinuousAt Q 0 := by unfold Q; fun_prop (disch := norm_num)
  have hQ : Q 0 = 1 := by simp [Q]
  have hl := (Real.continuousAt_log (x := Q 0) (by rw [hQ]; norm_num)).tendsto.comp
    (hc.tendsto.comp h)
  apply (show Tendsto (fun x : ℝ => Real.log (Q x⁻¹)/2) l (𝓝 0) by simpa [hQ] using hl.div_const 2).congr'
  filter_upwards [hn] with x hx
  congr 2
  dsimp [Q]
  rw [show (z.re*x⁻¹-1)^2+((z.im-y)*x⁻¹)^2 =
    ((z.re-x)^2+(z.im-y)^2)*(x^2)⁻¹ by field_simp [hx],
    show 1+(y*x⁻¹)^2 = (x^2+y^2)*(x^2)⁻¹ by field_simp [hx]]
  exact mul_div_mul_right _ _ (inv_ne_zero (pow_ne_zero _ hx))

theorem flat_horizontal_integral (z : ℂ) {y : ℝ} (hy : y ≠ 0) (hb : y ≠ z.im) (d : ℝ)
    (hi : Integrable (fun x : ℝ => d * (logKernel (z-⟨x,y⟩)-logKernel (-⟨x,y⟩)))) :
    (∫ x : ℝ, d * (logKernel (z-⟨x,y⟩)-logKernel (-⟨x,y⟩))) = 0 := by
  let A (x : ℝ) := x^2+y^2
  let B (x : ℝ) := (z.re-x)^2+(z.im-y)^2
  have ha (x) : 0 < A x := by dsimp [A]; positivity
  have hb' (x) : 0 < B x := by dsimp [B]; positivity
  let F (x : ℝ) := d*((Real.log (A x)-Real.log (B x))/2)
  have hd (x) : HasDerivAt F (d*(logKernel (z-⟨x,y⟩)-logKernel (-⟨x,y⟩))) x := by
    have hA : HasDerivAt A (2*x) x := by simpa [A] using (((hasDerivAt_id x).pow 2).add_const (y^2))
    have hB : HasDerivAt B (-2*(z.re-x)) x := by
      apply ((((hasDerivAt_id x).const_sub z.re).pow 2).add_const ((z.im-y)^2)).congr_deriv
      simp
    apply ((((hA.log (ha x).ne').sub (hB.log (hb' x).ne')).div_const 2).const_mul d).congr_deriv
    rw [logKernel_slice,show -(⟨x,y⟩ : ℂ) = 0-⟨x,y⟩ by simp,logKernel_slice]
    simp only [Complex.zero_re,Complex.zero_im,zero_sub,neg_sq,A,B]
    ring
  have hlim {l : Filter ℝ} (h : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hn : ∀ᶠ x in l, x ≠ 0) :
      Tendsto F l (𝓝 0) := by
    have he (x : ℝ) : Real.log (A x / B x) = Real.log (A x) - Real.log (B x) :=
      Real.log_div (ha x).ne' (hb' x).ne'
    simpa only [F,← he,mul_zero] using (logRatio_limit z y h hn).const_mul d
  have hbot := hlim tendsto_inv_atBot_zero ((eventually_lt_atBot (0:ℝ)).mono fun x hx => hx.ne)
  have htop := hlim tendsto_inv_atTop_zero ((eventually_gt_atTop (0:ℝ)).mono fun x hx => hx.ne')
  simpa using integral_of_hasDerivAt_of_tendsto hd hi hbot htop

/-- For every constant height, the corrected stream is identically zero at
all observation points, including on both horizontal reference lines. -/
theorem correctedStream_flat (c H : ℝ) (z : ℂ) : correctedStream c (fun _ => H) z = 0 := by
  let g := fun _ : ℝ => H
  let f (ζ : ℂ) := stripSource g ζ * (logKernel (z-ζ)-logKernel (-ζ))
  let F (xy : ℝ × ℝ) := f (Complex.measurableEquivRealProd.symm xy)
  have h := integrable_kernelDifference (g := g) (H := |H|) continuous_const (fun _ => le_rfl) z
  have hF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr h
  have hz : (∫ ζ, f ζ) = 0 := by
    have he : (∫ ζ, f ζ) = ∫ w, F w ∂volume.prod volume := by
      rw [← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding f).symm
    rw [he,integral_prod_symm F hF]
    apply integral_eq_zero_of_ae
    filter_upwards [hF.prod_left_ae,(volume : Measure ℝ).ae_ne 0,(volume : Measure ℝ).ae_ne z.im]
      with y hiy hy hb
    let d := stripSource g ⟨0,y⟩
    have heq (x : ℝ) : F (x,y) = d * (logKernel (z-⟨x,y⟩)-logKernel (-⟨x,y⟩)) := rfl
    simp_rw [heq] at hiy ⊢
    exact flat_horizontal_integral z hy hb d hiy
  rw [correctedStream_eq (g := g) (H := |H|) continuous_const (fun _ => le_rfl), hz, mul_zero]

end Muskat.Two
