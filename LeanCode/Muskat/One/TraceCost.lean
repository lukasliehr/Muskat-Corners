module

public import Muskat.One.TraceHolder
public import Muskat.One.ScaledWeights
public import Muskat.One.PinFunctionals

@[expose] public section

/-! # The real scalar trace-cost inequality -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof

def innerTraceCost (h : ℝ → ℝ) (m : ℝ → ℝ) (r : ℝ) := ∫ u in traceCore r, h u^(3/2:ℝ)*m u/u^2

theorem inner_trace_holder {h m : ℝ → ℝ} (hh : Measurable h) (hm : Measurable m)
    (hn : ∀ u, 0 ≤ h u) (hmn : ∀ u, 0 ≤ m u) {r : ℝ}
    (hi : IntegrableOn (fun u => h u/u^2) (traceCore r))
    (hcost : IntegrableOn (fun u => h u^(3/2:ℝ)*m u/u^2) (traceCore r)) :
    let B := ∫⁻ u in traceCore r, ENNReal.ofReal ((u^2)⁻¹)*(ENNReal.ofReal (m u^2))⁻¹
    B < ⊤ → (∫ u in traceCore r, h u/u^2)^3 ≤ innerTraceCost h m r ^2*B.toReal := by
  intro B hB
  let μ := volume.restrict (traceCore r)
  let W (u : ℝ) := ENNReal.ofReal ((u^2)⁻¹)
  let H (u : ℝ) := ENNReal.ofReal (h u)
  let M (u : ℝ) := ENNReal.ofReal (m u)
  have hw : Measurable W := ((measurable_id.pow_const 2).inv).ennreal_ofReal
  have hM : Measurable M := hm.ennreal_ofReal
  have hBeq : (∫⁻ u, W u*(M u^2)⁻¹ ∂μ) = B := by
    unfold B M W μ
    simp only [ENNReal.ofReal_pow (hmn _) 2]
  have hpos : ∀ᵐ u ∂μ, M u ≠ 0 ∧ M u ≠ ⊤ := by
    have H := ae_lt_top (hw.mul ((hM.pow_const 2).inv)) (hBeq.trans_ne hB.ne)
    filter_upwards [H,self_mem_ae_restrict (μ := (volume : Measure ℝ)) (measurableSet_traceCore r)] with u h₁ hu
    refine ⟨?_,ENNReal.ofReal_ne_top⟩
    intro hz
    have hp : 0 < W u := ENNReal.ofReal_pos.mpr (inv_pos.mpr (sq_pos_of_ne_zero (abs_pos.mp hu.1)))
    change W u*(M u^2)⁻¹ < ⊤ at h₁
    simp [hz,hp.ne'] at h₁
  have holder := weighted_trace_holder hw hh.ennreal_ofReal hM hpos
  have hiEq : ENNReal.ofReal (∫ u, h u/u^2 ∂μ) = ∫⁻ u, W u*H u ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun u => div_nonneg (hn _) (sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards with u
    rw [show h u/u^2=(u^2)⁻¹*h u by ring,ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
  have costEq : ENNReal.ofReal (innerTraceCost h m r) = ∫⁻ u, W u*H u^(3/2:ℝ)*M u ∂μ := by
    rw [innerTraceCost,ofReal_integral_eq_lintegral_ofReal hcost (ae_of_all _ fun u =>
      div_nonneg (mul_nonneg (Real.rpow_nonneg (hn _) _) (hmn _)) (sq_nonneg _))]
    apply lintegral_congr_ae
    filter_upwards with u
    rw [show h u^(3/2:ℝ)*m u/u^2 = (u^2)⁻¹*h u^(3/2:ℝ)*m u by ring,
      ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Real.rpow_nonneg (hn _) _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
    rw [ENNReal.ofReal_rpow_of_nonneg (hn _) (by norm_num : (0:ℝ)≤3/2)]
  rw [← hiEq,← costEq,hBeq] at holder
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hB.ne) holder
  have hi₀ : 0 ≤ ∫ u, h u/u^2 ∂μ := integral_nonneg (fun _ => div_nonneg (hn _) (sq_nonneg _))
  have hc₀ : 0 ≤ innerTraceCost h m r := integral_nonneg (fun _ =>
    div_nonneg (mul_nonneg (Real.rpow_nonneg (hn _) _) (hmn _)) (sq_nonneg _))
  simpa only [ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_ofReal hi₀,ENNReal.toReal_ofReal hc₀] using H

/-- Removing the fixed outer shell changes the moment by at most a constant
times the imposed height, independently of the inner pin. -/
theorem moment_core_error {a r : ℝ} (ha : 0 < a) (hr : 0 < r) {s : ℝ} (hs : 0 ≤ s)
    {h : ℝ → ℝ} (hb : ∀ u, h u ∈ Icc 0 s) (hi : Integrable (fun u => traceCutoff a ha u*h u/u^2))
    (hinner : IntegrableOn (fun u => h u/u^2) (traceCore r)) :
    traceMoment (fun u => traceCutoff a ha u*h u) ≤
      (∫ u in traceCore r, h u/u^2) + (6*a/r^2)*s := by
  let g (u : ℝ) := traceCutoff a ha u*h u/u^2
  let K := Icc (-(3*a)) (3*a)
  let F (u : ℝ) := (traceCore r).indicator (fun u => h u/u^2) u
  let f (u : ℝ) := K.indicator (fun _ => s/r^2) u
  have iF : Integrable F := hinner.integrable_indicator (measurableSet_traceCore r)
  have if' : Integrable f := (integrableOn_const (isCompact_Icc.measure_lt_top (μ := (volume : Measure ℝ))).ne).integrable_indicator measurableSet_Icc
  have bound (u : ℝ) : g u ≤ F u+f u := by
    have h₁ : traceCutoff a ha u*h u ≤ h u := mul_le_of_le_one_left (hb _).1 (traceCutoff a ha).le_one
    have h₂ : 0 ≤ f u := indicator_nonneg (fun _ _ => div_nonneg hs (sq_nonneg r)) _
    by_cases hc : u ∈ traceCore r
    · rw [show F u = h u/u^2 from indicator_of_mem hc _]
      exact (div_le_div_of_nonneg_right h₁ (sq_nonneg _)).trans (le_add_of_nonneg_right h₂)
    rw [show F u = 0 from indicator_of_notMem hc _,zero_add]
    by_cases hu : u ∈ K
    · rw [show f u = s/r^2 from indicator_of_mem hu _]
      rcases eq_or_ne u 0 with rfl | hn
      · simp [g,div_nonneg hs (sq_nonneg r)]
      have hs' : r ≤ |u| := le_of_not_gt (fun h' => hc ⟨abs_pos.mpr hn,h'⟩)
      exact div_le_div₀ hs (h₁.trans (hb _).2) (sq_pos_of_pos hr)
        (by simpa only [sq_abs] using (sq_le_sq₀ hr.le (abs_nonneg u)).mpr hs')
    · have hχ : traceCutoff a ha u = 0 := traceCutoff_zero ha (le_of_not_gt (fun ht => hu (abs_le.mp ht.le)))
      simp [g,f,hχ,hu]
  have H := integral_mono hi (iF.add if') bound
  change (∫ u, g u) ≤ ∫ u, F u+f u at H
  rw [integral_add iF if',show (∫ u, F u) = ∫ u in traceCore r, h u/u^2 from integral_indicator (measurableSet_traceCore r),
    show (∫ u, f u) = ∫ _ in K, s/r^2 from integral_indicator measurableSet_Icc,
    setIntegral_const,Measure.real,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0 ≤ 3*a- -(3*a))] at H
  exact H.trans_eq (by change _ + (3*a- -(3*a))*(s/r^2) = _; ring)

end Muskat.Proof
