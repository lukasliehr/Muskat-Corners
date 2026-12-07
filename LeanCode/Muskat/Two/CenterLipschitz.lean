module

public import Muskat.Two.ScaleDrift

@[expose] public section

/-! Lipschitz dependence of the drift on a moving center. Vertical slices
reduce the bound to the area between the graphs, weighted by (1+x²)⁻¹. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Muskat.Two

theorem density_difference_pointwise (g f : ℝ → ℝ) (x y : ℝ) :
    ‖driftDensity g ⟨x,y⟩ - driftDensity f ⟨x,y⟩‖ ≤
      (Ico (min (g x) (f x)) (max (g x) (f x))).indicator (fun _ => 2*(1+x^2)⁻¹) y := by
  let ζ : ℂ := ⟨x,y⟩
  have hw : 0 ≤ 2*(1+x^2)⁻¹ := by positivity
  have hh (h : 1 < ‖ζ‖) : ‖(ζ^2)⁻¹‖ ≤ 2*(1+x^2)⁻¹ := by
    have hx : |x| ≤ ‖ζ‖ := Complex.abs_re_le_norm ζ
    rw [norm_inv,norm_pow,← one_div,← div_eq_mul_inv]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [sq_abs x,mul_self_le_mul_self (abs_nonneg x) hx]
  change ‖driftDensity g ζ - driftDensity f ζ‖ ≤ _
  by_cases h : 1 < ‖ζ‖
  · have hdiff : driftDensity g ζ - driftDensity f ζ =
        (((below g).indicator (fun _ => (1:ℝ)) ζ - (below f).indicator (fun _ => 1) ζ : ℝ):ℂ) / ζ^2 := by
      simp only [driftDensity,h,if_true,stripSource,Complex.ofReal_sub,← sub_div]
      ring
    rw [hdiff]
    by_cases hg : y < g x <;> by_cases hf : y < f x
    · have hmem : y ∉ Ico (min (g x) (f x)) (max (g x) (f x)) := fun hmem => (lt_min hg hf).not_ge hmem.1
      simp [below,ζ,hg,hf,hmem]
    · have hmem : y ∈ Ico (min (g x) (f x)) (max (g x) (f x)) :=
        ⟨(min_le_right ..).trans (le_of_not_gt hf), hg.trans_le (le_max_left ..)⟩
      simpa [below,ζ,hg,hf,hmem,one_div] using hh h
    · have hmem : y ∈ Ico (min (g x) (f x)) (max (g x) (f x)) :=
        ⟨(min_le_left ..).trans (le_of_not_gt hg), hf.trans_le (le_max_right ..)⟩
      simpa [below,ζ,hg,hf,hmem,div_eq_mul_inv] using hh h
    · have hmem : y ∉ Ico (min (g x) (f x)) (max (g x) (f x)) :=
        fun hmem => (max_le (le_of_not_gt hg) (le_of_not_gt hf)).not_gt hmem.2
      simp [below,ζ,hg,hf,hmem]
  · simp only [driftDensity,h,if_false,sub_self,norm_zero]
    apply Set.indicator_nonneg
    exact fun _ _ => hw

/-- At scale one the drift coefficient is Lipschitz in the sup norm on the
graph heights. Each vertical slice of their symmetric difference has length
at most δ, and the horizontal weight integrates to 2π. -/
theorem affineDrift_lipschitz {g f : ℝ → ℝ} (hg : Continuous g) (hf : Continuous f)
    {H₁ H₂ δ : ℝ} (hgH : ∀ x, |g x| ≤ H₁) (hfH : ∀ x, |f x| ≤ H₂)
    (hδ : ∀ x, |g x - f x| ≤ δ) (c : ℝ) :
    ‖affineDrift c g - affineDrift c f‖ ≤ |c| * (2*Real.pi*δ) := by
  let D := fun ζ => driftDensity g ζ - driftDensity f ζ
  let F (xy : ℝ × ℝ) : ℝ := ‖D (Complex.measurableEquivRealProd.symm xy)‖
  have hi := (integrable_driftDensity hg hgH).sub (integrable_driftDensity hf hfH)
  have hF : Integrable F (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
      Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hi.norm
  have hfx : ∀ᵐ x : ℝ, Integrable (fun y => F (x,y)) := (integrable_prod_iff hF.1).mp hF |>.1
  have houter := hF.integral_prod_left
  have hbound : ∀ᵐ x : ℝ, ∫ y, F (x,y) ≤ δ*(2*(1+x^2)⁻¹) := by
    filter_upwards [hfx] with x hx
    let J := Ico (min (g x) (f x)) (max (g x) (f x))
    have hj : Integrable (J.indicator (fun _ => 2*(1+x^2)⁻¹)) :=
      (integrableOn_const (μ := (volume : Measure ℝ)) (s := J) (by
        simp [J,Real.volume_Ico])).integrable_indicator measurableSet_Ico
    apply (integral_mono hx hj (density_difference_pointwise g f x)).trans
    rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [measureReal_def,Real.volume_Ico,ENNReal.toReal_ofReal (by exact sub_nonneg.mpr (min_le_max))]
    rw [max_sub_min_eq_abs]
    simpa only [abs_sub_comm (f x) (g x)] using hδ x
  rw [affineDrift,affineDrift,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,← integral_sub
    (integrable_driftDensity hg hgH) (integrable_driftDensity hf hfH)]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  calc
    _ ≤ ∫ ζ, ‖D ζ‖ := norm_integral_le_integral_norm _
    _ = ∫ w, F w ∂volume.prod volume := by
      rw [← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
        Complex.measurableEquivRealProd.symm.measurableEmbedding (fun ζ => ‖D ζ‖)).symm
    _ = ∫ x, ∫ y, F (x,y) := integral_prod F hF
    _ ≤ ∫ x : ℝ, δ*(2*(1+x^2)⁻¹) := integral_mono_ae houter ((integrable_inv_one_add_sq.const_mul 2).const_mul δ) hbound
    _ = _ := by simp [integral_const_mul]; ring

/-- A common spatial Lipschitz bound for the graph gives a global center
Lipschitz estimate at every positive radius, uniformly over flow times. -/
theorem centeredDrift_space {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hH : ∀ x, |g x| ≤ H) (c : ℝ) {r : ℝ} (hr : 0 < r) (z v : ℂ) :
    ‖centeredDrift c g z r - centeredDrift c g v r‖ ≤
      (|c| * (2*Real.pi*((L:ℝ)+1))/r) * ‖z-v‖ := by
  let G (z : ℂ) (x : ℝ) := (g (z.re+r*x)-z.im)/r
  have hc (z : ℂ) : Continuous (G z) := by
    have := hg.continuous
    unfold G
    fun_prop
  have hb (z : ℂ) (x : ℝ) : |G z x| ≤ (H+|z.im|)/r := by
    dsimp [G]
    rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add_left (hH _) _)) hr.le
  have hdist (x : ℝ) : |G z x-G v x| ≤ ((L:ℝ)+1)*‖z-v‖/r := by
    dsimp only [G]
    rw [← sub_div,abs_div,abs_of_pos hr]
    apply div_le_div_of_nonneg_right _ hr.le
    rw [show (g (z.re+r*x)-z.im) - (g (v.re+r*x)-v.im) =
      (g (z.re+r*x)-g (v.re+r*x)) - (z.im-v.im) by ring]
    have hdiff := hg.dist_le_mul (z.re+r*x) (v.re+r*x)
    simp only [Real.dist_eq,add_sub_add_right_eq_sub] at hdiff
    have h₁ := Complex.abs_re_le_norm (z-v)
    have h₂ := Complex.abs_im_le_norm (z-v)
    rw [Complex.sub_re] at h₁
    rw [Complex.sub_im] at h₂
    exact (abs_sub ..).trans (by nlinarith [mul_le_mul_of_nonneg_left h₁ L.2])
  rw [centeredDrift_eq_rescaled _ _ _ hr,centeredDrift_eq_rescaled _ _ _ hr]
  apply (affineDrift_lipschitz (hc z) (hc v) (hb z) (hb v) hdist c).trans_eq
  ring

end Muskat.Two
