module

public import Muskat.Two.HolderRepresentative
public import Muskat.Two.HydraulicPair

@[expose] public section

/-! A homogeneous, uniformly elliptic planar conductivity solution admits
a continuous conjugate with the reciprocal homogeneous equation. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace Muskat.Two

def conjugateGradient (m : ℂ → ℝ) (D : ℂ → ℂ) (z : ℂ) : ℂ := m z • (Complex.I*D z)

theorem cfield_memLp {m : ℂ → ℝ} (hm : Measurable m) {M : ℝ} (hM : ∀ z, |m z| ≤ M)
    {D : ℂ → ℂ} {K : Set ℂ} (hD : MemLp D 2 (volume.restrict K)) :
    MemLp (fun z => m z • D z) 2 (volume.restrict K) :=
  (memLp_top_of_bound hm.aestronglyMeasurable M (.of_forall hM)).smul hD

theorem component_pair_integrable {D : ℂ → ℂ} (hD : ∀ K : Set ℂ, IsCompact K → MemLp D 2 (volume.restrict K))
    (A : ℂ →L[ℝ] ℝ) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    Integrable (fun z => A (D z)*φ z) :=
  (locallyIntegrable_of_compact_memLp (fun K hK => (hD K hK).continuousLinearMap_comp A)).integrable_smul_right_of_hasCompactSupport
    hφ.1.continuous hφ.2.1

theorem conductive_divergenceFree {m : ℂ → ℝ} {D : ℂ → ℂ}
    (hD : ∀ K : Set ℂ, IsCompact K → MemLp D 2 (volume.restrict K))
    (hm : Measurable m) {M : ℝ} (hM : ∀ z, |m z| ≤ M) (hc : ConductiveGradient m D) :
    DivergenceFree (fun z => m z • D z) := by
  intro φ hφ
  let V := fun z => m z • D z
  have hv (K : Set ℂ) (hK : IsCompact K) : MemLp V 2 (volume.restrict K) :=
    cfield_memLp hm hM (hD K hK)
  have h₁ : Integrable (fun z => (V z).re*spatialD 1 φ z) :=
    component_pair_integrable hv Complex.reCLM (spatialD_test hφ _)
  have h₂ : Integrable (fun z => (V z).im*spatialD Complex.I φ z) :=
    component_pair_integrable hv Complex.imCLM (spatialD_test hφ _)
  change (∫ z, (V z).re*spatialD 1 φ z) + (∫ z, (V z).im*spatialD Complex.I φ z) = 0
  rw [← integral_add h₁ h₂]
  have hi (z : ℂ) : fderiv ℝ φ z (V z) = (V z).re*spatialD 1 φ z + (V z).im*spatialD Complex.I φ z := by
    have hh : (V z).re • (1:ℂ)+(V z).im • Complex.I = V z := by simp [Complex.real_smul]
    calc
      _ = fderiv ℝ φ z ((V z).re • 1 + (V z).im • Complex.I) := congrArg _ hh.symm
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul,spatialD]
  simp_rw [← hi,V,map_smul,smul_eq_mul]
  exact hc φ hφ

theorem WeakSpatialGradient.rotated_divergenceFree {w : ℂ → ℝ} {D : ℂ → ℂ}
    (hw : WeakSpatialGradient w D) : DivergenceFree (fun z => Complex.I*D z) := by
  intro φ hφ
  have hx := (hw.2 _ (spatialD_test hφ Complex.I)).1
  have hy := (hw.2 _ (spatialD_test hφ 1)).2
  rw [mixedPartials hφ Complex.I 1] at hy
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,
    neg_mul,integral_neg]
  linarith

theorem WeakSpatialGradient.neg {w : ℂ → ℝ} {D : ℂ → ℂ} (h : WeakSpatialGradient w D) :
    WeakSpatialGradient (-w) (-D) := by
  refine ⟨fun K hK => ⟨(h.1 K hK).1.neg,(h.1 K hK).2.neg⟩,?_⟩
  intro φ hφ
  simpa only [Pi.neg_apply,Complex.neg_re,Complex.neg_im,neg_mul,integral_neg,neg_neg] using
    And.intro (congrArg Neg.neg ((h.2 φ hφ).1)) (congrArg Neg.neg ((h.2 φ hφ).2))

/-- The stream primitive of the conductive flux, with sign chosen to give
vₓ=−m uᵧ and vᵧ=m uₓ. -/
theorem conjugate_exists {w : ℂ → ℝ} {D : ℂ → ℂ} {m : ℂ → ℝ} (hw : WeakSpatialGradient w D)
    (hc : ConductiveGradient m D) (hm : Measurable m)
    {l M : ℝ} (hl : 0 < l) (hbound : ∀ z, l ≤ m z ∧ m z ≤ M) :
    ∃ v : ℂ → ℝ, Continuous v ∧ WeakSpatialGradient v (conjugateGradient m D) ∧
      ConductiveGradient (fun z => (m z)⁻¹) (conjugateGradient m D) := by
  have hpos (z) := hl.trans_le (hbound z).1
  have hM : 0 < M := (hpos 0).trans_le (hbound 0).2
  have hmass (z) : |m z| ≤ M := by rw [abs_of_pos (hpos _)]; exact (hbound z).2
  let V := fun z => m z • D z
  have hV (K : Set ℂ) (hK : IsCompact K) : MemLp V 2 (volume.restrict K) :=
    cfield_memLp hm hmass (hw.1 K hK).2
  have hvdiv := conductive_divergenceFree (fun K hK => (hw.1 K hK).2) hm hmass hc
  obtain ⟨s,hs,_⟩ := streamPrimitive_of_div V hV hvdiv
  have hG : -(fun z : ℂ => (⟨(V z).im,-(V z).re⟩ : ℂ)) = conjugateGradient m D := by
    funext z; apply Complex.ext <;> simp [conjugateGradient,V,Complex.real_smul,Complex.mul_re,Complex.mul_im]
  have hgs := hs.neg
  rw [hG] at hgs
  have hrot := hw.rotated_divergenceFree
  have hnew : ConductiveGradient (fun z => (m z)⁻¹) (conjugateGradient m D) := by
    intro φ hφ
    have he (z : ℂ) : (m z)⁻¹*fderiv ℝ φ z (conjugateGradient m D z) =
        -(D z).im*spatialD 1 φ z + (D z).re*spatialD Complex.I φ z := by
      have hh : Complex.I*D z = -(D z).im • (1:ℂ)+(D z).re • Complex.I := by
        apply Complex.ext <;> simp [Complex.real_smul,Complex.mul_re,Complex.mul_im]
      rw [conjugateGradient,map_smul,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (hpos z).ne',one_mul,hh,
        map_add,map_smul,map_smul]; rfl
    have hx : Integrable (fun z => (D z).im*spatialD 1 φ z) :=
      component_pair_integrable (fun K hK => (hw.1 K hK).2) Complex.imCLM (spatialD_test hφ _)
    have hy : Integrable (fun z => (D z).re*spatialD Complex.I φ z) :=
      component_pair_integrable (fun K hK => (hw.1 K hK).2) Complex.reCLM (spatialD_test hφ _)
    have H := hrot φ hφ
    simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,zero_mul,one_mul,zero_sub,zero_add,neg_mul,integral_neg] at H
    have hi : Integrable (fun z => -((D z).im*spatialD 1 φ z)) := hx.neg
    simp only [he,neg_mul,integral_add hi hy,integral_neg,H]
  obtain ⟨_,_,_,_,hrep⟩ := streamHolder (inv_pos.mpr hM) (inv_pos.mpr hl)
  have hbounds (z : ℂ) : M⁻¹ ≤ (m z)⁻¹ ∧ (m z)⁻¹ ≤ l⁻¹ :=
    ⟨inv_anti₀ (hpos z) (hbound z).2,inv_anti₀ hl (hbound z).1⟩
  have hh := hrep hgs hnew hm.inv hbounds
  exact ⟨continuousRepresentative (-s),hh.1,hh.2.2.1,hnew⟩

end Muskat.Two
