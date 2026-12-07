module

public import Muskat.Two.Conjugate

@[expose] public section

/-! Translation and dilation for the weak gradient and divergence-form
transmission equations. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

def zoom (c : ℂ) (r : ℝ) (z : ℂ) := c+r • z

theorem zoom_integral (c : ℂ) {r : ℝ} (hr : 0 < r) (g : ℂ → ℝ) :
    (∫ z, g (zoom c r z)) = (r^2)⁻¹*(∫ z,g z) := by
  simpa only [zoom,Complex.finrank_real_complex,smul_eq_mul,integral_add_left_eq_self g c] using
    volume.integral_comp_smul_of_nonneg (fun z : ℂ => g (c+z)) r (hR := hr.le)

theorem compact_memLp_zoom {E : Type*} [NormedAddCommGroup E] {u : ℂ → E}
    (hu : ∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K)) (c : ℂ) {r : ℝ} (hr : 0 < r)
    {K : Set ℂ} (hK : IsCompact K) : MemLp (fun z => u (zoom c r z)) 2 (volume.restrict K) := by
  let A := zoom c r '' K
  have hc : Continuous (zoom c r) := continuous_const.add ((continuous_const (y := r)).smul continuous_id)
  have hA : IsCompact A := hK.image hc
  have hf := (memLp_indicator_iff_restrict hA.measurableSet.nullMeasurableSet).mpr (hu A hA)
  let F := A.indicator u
  have hm : Measure.QuasiMeasurePreserving (zoom c r) (volume : Measure ℂ) volume :=
    (measurePreserving_add_left volume c).quasiMeasurePreserving.comp (Measure.quasiMeasurePreserving_smul volume hr.ne')
  have hg : AEStronglyMeasurable (fun z => F (zoom c r z)) volume := hf.aestronglyMeasurable.comp_quasiMeasurePreserving hm
  have hglobal : MemLp (fun z => F (zoom c r z)) 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm hg).mpr
    exact (integrable_comp_smul_iff volume (fun z : ℂ => ‖F (c+z)‖^2) hr.ne').mpr
      ((hf.integrable_norm_pow (p := 2) (by norm_num)).comp_add_left c)
  apply (hglobal.restrict K).ae_eq
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz
  exact indicator_of_mem (show zoom c r z ∈ A from mem_image_of_mem _ hz) _

def zoomTest (c : ℂ) (r : ℝ) (φ : ℂ → ℝ) (z : ℂ) := φ (r⁻¹ • (z-c))

theorem zoomTest_laws (c : ℂ) {r : ℝ} (hr : 0 < r) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    IsTestOn univ (zoomTest c r φ) ∧ (∀ z,zoomTest c r φ (zoom c r z) = φ z) ∧
    ∀ z e, fderiv ℝ (zoomTest c r φ) (zoom c r z) e = r⁻¹*fderiv ℝ φ z e := by
  let e := (Homeomorph.addRight (-c)).trans (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  refine ⟨⟨hφ.1.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub contDiff_const)),hφ.2.1.comp_homeomorph e,subset_univ _⟩,
    ?_,?_⟩
  · intro z
    simp only [zoomTest,zoom,add_sub_cancel_left,smul_smul,inv_mul_cancel₀ hr.ne',one_smul]
  · intro z v
    have hh := ((hφ.1.differentiable (by simp) _).hasFDerivAt.comp (zoom c r z)
      (((hasFDerivAt_id (zoom c r z)).sub_const c).const_smul r⁻¹)).fderiv
    change fderiv ℝ (φ ∘ (r⁻¹ • fun y => id y-c)) (zoom c r z) v = _
    rw [hh]
    simp [zoom,hr.ne']

theorem WeakSpatialGradient.zoom_only {u : ℂ → ℝ} {D : ℂ → ℂ}
    (hw : WeakSpatialGradient u D) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    WeakSpatialGradient (fun z => u (zoom c r z)) (fun z => r • D (zoom c r z)) := by
  refine ⟨fun K hK => ⟨compact_memLp_zoom (fun S h => (hw.1 S h).1) c hr hK,
    (compact_memLp_zoom (fun S h => (hw.1 S h).2) c hr hK).const_smul r⟩,?_⟩
  intro φ hφ
  obtain ⟨ht,hv,hd⟩ := zoomTest_laws c hr hφ
  have he (A : ℂ →L[ℝ] ℝ) (e : ℂ)
      (h : (∫ z, u z*spatialD e (zoomTest c r φ) z) = -(∫ z,A (D z)*zoomTest c r φ z)) :
      (∫ z, u (zoom c r z)*spatialD e φ z) = -(∫ z,A (r • D (zoom c r z))*φ z) := by
    have hl := zoom_integral c hr (fun z => u z*spatialD e (zoomTest c r φ) z)
    have hR := zoom_integral c hr (fun z => A (D z)*zoomTest c r φ z)
    simp only [spatialD,hd] at hl
    simp only [hv] at hR
    have hL (z) : u (zoom c r z)*(r⁻¹*fderiv ℝ φ z e) = r⁻¹*(u (zoom c r z)*spatialD e φ z) := by
      dsimp [spatialD]; ring
    simp only [hL,integral_const_mul] at hl
    change (∫ z,u z*(fderiv ℝ (zoomTest c r φ) z e)) = _ at h
    rw [h] at hl
    simp only [map_smul,smul_eq_mul,mul_assoc,integral_const_mul]
    rw [mul_neg,← hR] at hl
    field_simp [hr.ne'] at hl
    linarith
  exact ⟨he Complex.reCLM 1 ((hw.2 _ ht).1),he Complex.imCLM Complex.I ((hw.2 _ ht).2)⟩

theorem WeakSpatialGradient.normalize {u : ℂ → ℝ} {D : ℂ → ℂ} (h : WeakSpatialGradient u D) (m g : ℝ) :
    WeakSpatialGradient (fun z => (u z-m)/g) (fun z => g⁻¹ • D z) := by
  refine ⟨fun K hK => ?_,?_⟩
  · letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    refine ⟨?_,(h.1 K hK).2.const_smul g⁻¹⟩
    simpa only [div_eq_mul_inv,Pi.sub_apply] using ((h.1 K hK).1.sub (memLp_const m)).mul_const g⁻¹
  · intro φ hφ
    have hu := locallyIntegrable_of_compact_memLp (fun K hK => (h.1 K hK).1)
    have he (A : ℂ →L[ℝ] ℝ) (e : ℂ) (hh : (∫ z,u z*spatialD e φ z) = -(∫ z,A (D z)*φ z)) :
        (∫ z,(u z-m)/g*spatialD e φ z) = -(∫ z,A (g⁻¹ • D z)*φ z) := by
      have ht := spatialD_test hφ e
      have hi : Integrable (fun z => u z*spatialD e φ z) := hu.integrable_smul_right_of_hasCompactSupport ht.1.continuous ht.2.1
      have ht' := ht.1.continuous.integrable_of_hasCompactSupport (μ := volume) ht.2.1
      simp only [div_mul_eq_mul_div,integral_div,sub_mul,integral_sub hi (ht'.const_mul m),
        integral_const_mul,integral_partial_zero hφ, mul_zero,sub_zero,map_smul,smul_eq_mul,mul_assoc,hh]
      ring
    exact ⟨he Complex.reCLM 1 ((h.2 φ hφ).1),he Complex.imCLM Complex.I ((h.2 φ hφ).2)⟩

theorem WeakSpatialGradient.zoom_normalize {u : ℂ → ℝ} {D : ℂ → ℂ}
    (hw : WeakSpatialGradient u D) (c : ℂ) {r : ℝ} (hr : 0 < r) (m g : ℝ) :
    WeakSpatialGradient (fun z => (u (zoom c r z)-m)/g) (fun z => (r/g) • D (zoom c r z)) := by
  have h := (hw.zoom_only c hr).normalize m g
  simpa only [smul_smul,div_eq_mul_inv,mul_comm g⁻¹ r] using h

theorem ConductiveGradient.zoom_normalize {m : ℂ → ℝ} {D : ℂ → ℂ} (h : ConductiveGradient m D)
    (c : ℂ) {r : ℝ} (hr : 0 < r) (N : ℝ) :
    ConductiveGradient (fun z => m (zoom c r z)) (fun z => (r/N) • D (zoom c r z)) := by
  intro φ hφ
  obtain ⟨ht,_,hd⟩ := zoomTest_laws c hr hφ
  have H := h _ ht
  have hh := zoom_integral c hr (fun z => m z*fderiv ℝ (zoomTest c r φ) z (D z))
  rw [H,mul_zero] at hh
  have he (z) : m (zoom c r z) *fderiv ℝ (zoomTest c r φ) (zoom c r z) (D (zoom c r z)) =
      r⁻¹*(m (zoom c r z)*fderiv ℝ φ z (D (zoom c r z))) := by rw [hd]; ring
  simp only [he,integral_const_mul] at hh
  have hz := (mul_eq_zero.mp hh).resolve_left (inv_ne_zero hr.ne')
  simp only [map_smul,smul_eq_mul,mul_left_comm (m _) (r/N),integral_const_mul,hz,mul_zero]

end Muskat.Two
