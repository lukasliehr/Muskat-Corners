module

public import Muskat.One.Necessity
public import Muskat.One.LoadLimits

@[expose] public section

/-! # Integrability at the apex and the size of the vertical samples -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem positive_interval_integrable {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ t > 0, 0 ≤ f t)
    {R : ℝ} (hR : 0 < R) (hfin : (∫⁻ x in Ioo 0 R, ENNReal.ofReal (f x)) < ⊤) :
    IntervalIntegrable f volume 0 R := by
  apply (intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mpr
  refine ⟨hf.aestronglyMeasurable,hasFiniteIntegral_iff_enorm.mpr ?_⟩
  apply lt_of_eq_of_lt _ hfin
  apply lintegral_congr_ae
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioo] with x hx
  exact Real.enorm_eq_ofReal (hn x hx.1)

theorem tail_primitive_continuous {f : ℝ → ℝ} {R : ℝ} (hR : 0 < R) (hi : IntervalIntegrable f volume 0 R) :
    Tendsto (fun r : ℝ => ∫ x in 0..r, f x) (𝓝[>] 0) (𝓝 0) := by
  have hi' : IntegrableOn f (uIcc 0 R) := by
    rw [uIcc_of_le hR.le]
    exact (integrableOn_Icc_iff_integrableOn_Ioo).mpr ((intervalIntegrable_iff_integrableOn_Ioo_of_le hR.le).mp hi)
  have hc := intervalIntegral.continuousOn_primitive_interval hi' 
  rw [uIcc_of_le hR.le] at hc
  have H := (hc 0 ⟨le_rfl,hR.le⟩).tendsto
  have hs : Icc (0:ℝ) R ∈ 𝓝[>] 0 := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR)] with x hx hx'
    exact ⟨le_of_lt (show 0 < x from hx),le_of_lt (show x<R from hx')⟩
  simpa only [intervalIntegral.integral_same] using H.mono_left (le_inf nhdsWithin_le_nhds (le_principal_iff.mpr hs))

theorem inverseRadius_tail {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) {r : ℝ} (hr : 0 < r)
    (hi : scaleIntegral C.F (apex g x₀) r < ⊤) :
    Tendsto (fun y => (scaleIntegral C.F (apex g x₀) y).toReal) (𝓝[>] 0) (𝓝 0) := by
  let f (z : ℝ) := (‖pressureRay C.F z-apex g x₀‖^2)⁻¹
  have hf : Measurable f := by
    have H : Continuous (pressureRay C.F) := by unfold pressureRay; fun_prop
    exact (((H.sub continuous_const).norm.pow 2).measurable.inv)
  have hn (y : ℝ) : 0 ≤ f y := inv_nonneg.mpr (sq_nonneg _)
  have ht := tail_primitive_continuous hr (positive_interval_integrable hf (fun t _ => hn t) hr hi)
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
  rw [intervalIntegral.integral_of_le (le_of_lt (show 0<y from hy)),← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hn) hf.aestronglyMeasurable

/-- The nonnegative monotone numerator of a finite detector satisfies
p(r)=o(r²). The dyadic shell [r,2r] already controls the quotient. -/
theorem subquadratic_sample_of_finite {p : ℝ → ℝ} (hp : Measurable p)
    (hn : ∀ x > 0, 0 ≤ p x) (hm : MonotoneOn p (Ioi 0)) {R : ℝ} (hR : 0 < R)
    (hfin : (∫⁻ x in Ioo 0 R, ENNReal.ofReal (p x/x^3)) < ⊤) :
    Tendsto (fun r => p r/r^2) (𝓝[>] 0) (𝓝 0) := by
  let f (x : ℝ) := p x/x^3
  have hi := positive_interval_integrable (hp.div (measurable_id.pow_const 3))
    (fun x hx => div_nonneg (hn x hx) (pow_nonneg hx.le _)) hR hfin
  have ht := tail_primitive_continuous hR hi
  let F (r : ℝ) := ∫ x in 0..r, f x
  have hd : Tendsto (fun r : ℝ => 2*r) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa only [Pi.mul_apply,id_eq,mul_zero] using ((continuous_const.mul continuous_id).continuousAt (x := (0:ℝ))).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0)) (f := fun x : ℝ => 2*x)
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
      change 0 < 2*r; exact mul_pos (by norm_num) hr
  have hlim : Tendsto (fun r => 8*(F (2*r)-F r)) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto F (𝓝[>] 0) (𝓝 0) := ht
    simpa [Function.comp_def] using ((hh.comp hd).sub hh).const_mul 8
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr
    exact div_nonneg (hn r hr) (sq_nonneg _)
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    hd.eventually (mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hR))] with r hr hrR
  change 0 < r at hr
  change 2*r < R at hrR
  have hrr : r ≤ 2*r := by linarith
  have h₂ : IntervalIntegrable f volume 0 (2*r) := hi.mono_set (by
    simp only [uIcc_of_le (by positivity : 0 ≤ 2*r),uIcc_of_le hR.le]
    exact Icc_subset_Icc_right hrR.le)
  have h₁ : IntervalIntegrable f volume 0 r := h₂.mono_set (by
    simp only [uIcc_of_le hr.le,uIcc_of_le (by positivity : 0 ≤ 2*r)]; exact Icc_subset_Icc_right hrr)
  have hmid := h₁.symm.trans h₂
  have H := intervalIntegral.integral_mono_on hrr (f := fun _ => p r/(2*r)^3) intervalIntegrable_const hmid
    (fun x hx => div_le_div₀ (hn x (hr.trans_le hx.1)) (hm hr (hr.trans_le hx.1) hx.1)
      (pow_pos (hr.trans_le hx.1) _) (pow_le_pow_left₀ (hr.trans_le hx.1).le hx.2 _))
  have he := intervalIntegral.integral_add_adjacent_intervals h₁ hmid
  rw [intervalIntegral.integral_const,smul_eq_mul] at H
  have he' : (2*r-r)*(p r/(2*r)^3) = (p r/r^2)/8 := by field_simp [hr.ne']; ring
  rw [he'] at H
  dsimp only [F]
  linarith only [H,he]

end Muskat.Proof
