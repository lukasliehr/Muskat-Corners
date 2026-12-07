module

public import Muskat.Two.Annuli
public import Muskat.Two.Basic

@[expose] public section

/-! Static wedge blowup and the scale covariance of its renormalized stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def wedge (p q x : ℝ) : ℝ := if x < 0 then p*x else q*x

theorem wedge_continuous (p q : ℝ) : Continuous (wedge p q) := by
  have he (x : ℝ) : wedge p q x = p*min x 0 + q*max x 0 := by
    by_cases h : x < 0
    · simp [wedge,h,h.le]
    · simp [wedge,h,le_of_not_gt h]
  simp_rw [funext he]
  fun_prop

theorem wedge_scale (p q x : ℝ) {r : ℝ} (hr : 0 < r) : wedge p q (r*x) = r*wedge p q x := by
  have hh : r*x < 0 ↔ x < 0 := by simpa using (show r*x < r*0 ↔ x < 0 from mul_lt_mul_iff_right₀ hr)
  simp only [wedge,hh]
  split_ifs <;> ring

/-- Two secant slopes give local uniform blowup of the initial graph to its
piecewise affine cone, with no derivative assumptions on the flanks. -/
theorem corner_wedge_blowup {g : ℝ → ℝ} {x : ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hc : IsCorner g x) :
    ∃ p q : ℝ, p ≠ q ∧ ∀ B > 0, TendstoUniformlyOn
      (fun r y : ℝ => (g (x+r*y)-g x)/r) (wedge p q) (𝓝[>] 0) (Icc (-B) B) := by
  obtain ⟨p,q,hpq,hfit⟩ := approxCorner hg hc
  refine ⟨p,q,hpq,?_⟩
  intro B hB
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  let δ := ε/(2*B)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨ρ,hρ,hh⟩ := hfit δ hδ
  filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds (Iio_mem_nhds (div_pos hρ hB))] with r hr hrr
  have hr' : 0 < r := hr
  have hR : r*B < ρ := (lt_div_iff₀ hB).mp hrr
  have he' : δ*B < ε := by dsimp [δ]; field_simp [hB.ne']; nlinarith
  intro y hy
  rw [dist_comm,Real.dist_eq,div_sub' hr'.ne',abs_div,abs_of_pos hr',div_lt_iff₀ hr']
  by_cases hn : y < 0
  · have hy' : -(r*y) ∈ Ioc 0 ρ := ⟨by nlinarith,by nlinarith [mul_le_mul_of_nonneg_left hy.1 hr'.le]⟩
    have H := (hh.2.2 _ hy').1
    rw [sub_neg_eq_add] at H
    rw [wedge,if_pos hn]
    rw [show g (x+r*y)-g x-r*(p*y) = -(g x-g (x+r*y)-p*(-(r*y))) by ring,abs_neg]
    nlinarith [mul_le_mul_of_nonneg_left hy.1 (mul_nonneg hδ.le hr'.le),mul_lt_mul_of_pos_right he' hr']
  · by_cases h0 : y = 0
    · simp [h0,wedge,mul_pos he hr']
    have hy' : r*y ∈ Ioc 0 ρ := ⟨mul_pos hr' (lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm h0)),
      (mul_le_mul_of_nonneg_left hy.2 hr'.le).trans hR.le⟩
    have H := (hh.2.2 _ hy').2
    rw [wedge,if_neg hn,show r*(q*y) = q*(r*y) by ring]
    nlinarith [mul_le_mul_of_nonneg_left hy.2 (mul_nonneg hδ.le hr'.le),mul_lt_mul_of_pos_right he' hr']

theorem wedge_source_scale (p q : ℝ) {r : ℝ} (hr : 0 < r) (ζ : ℂ) :
    stripSource (wedge p q) (r • ζ) = stripSource (wedge p q) ζ := by
  have h : (r • ζ).im < wedge p q (r • ζ).re ↔ ζ.im < wedge p q ζ.re := by
    simp [Complex.real_smul,wedge_scale _ _ _ hr,mul_lt_mul_iff_right₀ hr]
  have h0 : (r • ζ).im < 0 ↔ ζ.im < 0 := by
    simpa [Complex.real_smul] using (show r*ζ.im < r*0 ↔ ζ.im < 0 from mul_lt_mul_iff_right₀ hr)
  simp only [stripSource,Set.indicator,below,Set.mem_setOf_eq,h,h0]

/-- Expanding an exact wedge introduces only its inverse-square annular
moment. This form is sufficient on the right test flank at scales λ≥1. -/
theorem wedgeStream_scale {r : ℝ} (hr : 1 ≤ r) (p q c : ℝ) (Z : ℂ) :
    renormalizedStream c (wedge p q) (r • Z) =
      r*renormalizedStream c (wedge p q) Z -
        c*r*(∫ ζ, stripSource (wedge p q) ζ * (Z*annularKernel r⁻¹ 1 ζ).re) := by
  have hp := zero_lt_one.trans_le hr
  let f := wedge p q
  let A (ζ : ℂ) := stripSource f ζ*kernelBracket (r • Z) ζ
  let B (ζ : ℂ) := stripSource f ζ*kernelBracket Z ζ
  let J (ζ : ℂ) := stripSource f ζ*(Z*annularKernel r⁻¹ 1 ζ).re
  have hlog (z : ℂ) : logKernel (r • z) = logKernel z/r := by
    simp [logKernel,Complex.real_smul,mul_inv_rev,← Complex.ofReal_inv,div_eq_mul_inv]
  have ha (ζ : ℂ) : A (r • ζ) = (B ζ + J ζ)/r := by
    have hcone : stripSource f (r • ζ) = stripSource f ζ := wedge_source_scale p q hp ζ
    have hcut : (1 < ‖r • ζ‖) ↔ r⁻¹ < ‖ζ‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,← one_div,div_lt_iff₀ hp,mul_comm (‖ζ‖)]
    have hc : ((r • Z)/(r • ζ)^2).re = (Z/ζ^2).re/r := by
      have hh : (r • Z)/(r • ζ)^2 = (r⁻¹ : ℝ) • (Z/ζ^2) := by
        simp only [Complex.real_smul,mul_pow,Complex.ofReal_inv]
        have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        by_cases hn : ζ = 0
        · simp [hn]
        · field_simp [hr',hn]
      calc
        _ = (r⁻¹ • (Z/ζ^2)).re := congrArg Complex.re hh
        _ = _ := by rw [← Complex.reCLM_apply,map_smul]; change r⁻¹*(Z/ζ^2).re = _; ring
    simp only [A,B,J,hcone,kernelBracket,← smul_sub,← smul_neg,hlog,hcut,hc,annularKernel]
    by_cases h₁ : r⁻¹ < ‖ζ‖ <;> by_cases h₂ : 1 < ‖ζ‖
    · simp [h₁,h₂,h₂.not_ge]; ring
    · simp [h₁,h₂,le_of_not_gt h₂,div_eq_mul_inv]; ring
    · exact (h₁ ((inv_le_one_of_one_le₀ hr).trans_lt h₂)).elim
    · simp [h₁,h₂]; ring
  have hiB := integrable_renormalizedStream (wedge_continuous p q) Z
  have hiJ : Integrable J := by
    have hk := Complex.reCLM.integrable_comp ((integrable_annularKernel (R := 1) (inv_pos.mpr hp)).const_mul Z)
    apply hk.norm.mono'
    · apply (measurable_stripSource (wedge_continuous p q)).aestronglyMeasurable.mul
      exact hk.aestronglyMeasurable
    · filter_upwards with ζ
      dsimp only [J]
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (abs_stripSource_le _ _)
  have hchange := volume.integral_comp_smul_of_nonneg A r (hR := hp.le)
  simp only [ha,integral_div,integral_add (by exact hiB : Integrable B) hiJ,
    Complex.finrank_real_complex,smul_eq_mul] at hchange
  change -c*(∫ ζ, A ζ) = r*(-c*(∫ ζ, B ζ)) - c*r*(∫ ζ, J ζ)
  field_simp [hp.ne'] at hchange
  linear_combination c*hchange

end Muskat.Two
