module

public import Muskat.Two.LocalMollifier

@[expose] public section

/-! Compactly smooth approximations to the stream of a divergence-free
slice. The normalization is the area mean on the fixed unit disk. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace Muskat.Two

theorem smoothed_eq_moment (u : ℂ → ℝ) (n : ℕ) (x : ℂ) :
    smoothed u n x = testMoment u ((smoothingBump n).normed volume) (-x) := by
  let b := (smoothingBump n).normed volume
  change (∫ y, b y*u (x-y)) = ∫ y, u y*b (y+(-x))
  rw [← integral_sub_left_eq_self (fun z : ℂ => b z*u (x-z)) volume x]
  congr 1
  funext y
  have he : b (x-y) = b (y+(-x)) := by
    rw [show x-y = -(y+(-x)) by abel]
    exact (smoothingBump n).normed_neg _
  rw [sub_sub_cancel,he,mul_comm]

theorem smoothed_spatialD {u : ℂ → ℝ} (hu : LocallyIntegrable u) (n : ℕ) (e x : ℂ) :
    spatialD e (smoothed u n) x = -testMoment u (spatialD e ((smoothingBump n).normed volume)) (-x) := by
  let b := (smoothingBump n).normed volume
  have hb : IsTestOn univ b := ⟨(smoothingBump n).contDiff_normed,(smoothingBump n).hasCompactSupport_normed,subset_univ _⟩
  have he : smoothed u n = testMoment u b ∘ Neg.neg := funext (smoothed_eq_moment u n)
  have hh := ((testMoment_smooth hu hb).differentiable (by simp) (-x)).hasFDerivAt.comp x
    ((hasFDerivAt_id (𝕜 := ℝ) x).neg)
  rw [he,spatialD,hh.fderiv]
  simp only [ContinuousLinearMap.comp_apply,neg_apply,ContinuousLinearMap.id_apply,map_neg]
  exact congrArg Neg.neg (congrFun (testMoment_spatialD hu hb e) _)

/-- Covector obtained by quarter-rotating a planar velocity. -/
def streamForm (v₁ v₂ : ℂ → ℝ) (z : ℂ) : ℂ →L[ℝ] ℝ := v₂ z • Complex.reCLM - v₁ z • Complex.imCLM

theorem smooth_streamPrimitive {v₁ v₂ : ℂ → ℝ} (h₁ : ContDiff ℝ 1 v₁) (h₂ : ContDiff ℝ 1 v₂)
    (hdiv : ∀ z, spatialD 1 v₁ z + spatialD Complex.I v₂ z = 0) :
    ∃ w : ℂ → ℝ, ContDiff ℝ 1 w ∧ (∀ z, fderiv ℝ w z = streamForm v₁ v₂ z) ∧ diskMean w 0 1 = 0 := by
  let form :=  streamForm v₁ v₂
  have hω : ContDiff ℝ 1 form := (h₂.smul contDiff_const).sub (h₁.smul contDiff_const)
  have he (z e d : ℂ) : fderiv ℝ form z e d = spatialD e v₂ z * d.re - spatialD e v₁ z * d.im := by
    have hh := (((h₂.differentiable (by decide) z).hasFDerivAt.smul_const Complex.reCLM).sub
      ((h₁.differentiable (by decide) z).hasFDerivAt.smul_const Complex.imCLM)).fderiv
    change (fderiv ℝ ((fun z => v₂ z • Complex.reCLM) - fun z => v₁ z • Complex.imCLM) z e) d = _
    rw [hh]
    simp [spatialD]
  have hcomp (v : ℂ → ℝ) (z e : ℂ) : spatialD e v z = e.re * spatialD 1 v z + e.im * spatialD Complex.I v z := by
    have h : e.re • (1:ℂ)+e.im • Complex.I = e := by simp [Complex.real_smul]
    calc
      _ = fderiv ℝ v z (e.re • 1+e.im • Complex.I) := congrArg _ h.symm
      _ = _ := by simp only [map_add,map_smul,smul_eq_mul,spatialD]
  obtain ⟨W,hW⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric
    isOpen_univ (hω.differentiable (by decide)).differentiableOn (by
      intro z _ e d
      rw [he,he,hcomp _ _ e,hcomp _ _ e,hcomp _ _ d,hcomp _ _ d]
      linear_combination (e.im*d.re-e.re*d.im)*(hdiv z))
  have hd (z) := hW z (mem_univ _)
  have heq : fderiv ℝ W = form := funext fun z => (hd z).fderiv
  have hC : ContDiff ℝ 1 W := contDiff_one_iff_fderiv.mpr ⟨fun z => (hd z).differentiableAt,heq ▸ hω.continuous⟩
  let K := closedBall (0:ℂ) 1
  let m := diskMean W 0 1
  let w (z : ℂ) := W z-m
  have hM : 0 < volume.real K := by simp [K,measureReal_def,Complex.volume_closedBall,Real.pi_pos]
  have hi : IntegrableOn W K := hC.continuous.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  refine ⟨w,hC.sub contDiff_const,?_,?_⟩
  · intro z
    exact ((hd z).sub_const m).fderiv
  · change (∫ z in K, W z-m)/volume.real K = 0
    rw [integral_sub hi (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne),setIntegral_const,
      smul_eq_mul,show m = (∫ z in K, W z)/volume.real K from rfl,mul_div_cancel₀ _ hM.ne',sub_self,zero_div]

/-- The component form of distributional zero divergence. -/
def DivergenceFree (u : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, IsTestOn univ φ →
    (∫ z, (u z).re*spatialD 1 φ z) + (∫ z, (u z).im*spatialD Complex.I φ z) = 0

/-- Every mollification of a locally square-integrable divergence-free field
admits a smooth stream with one common area-mean normalization. -/
theorem mollifiedStreamPrimitive_of_div (u : ℂ → ℂ)
    (hu : ∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K)) (hdiv : DivergenceFree u) (n : ℕ) :
    let u₁ := smoothed (fun z => (u z).re) n
    let u₂ := smoothed (fun z => (u z).im) n
    ∃ w : ℂ → ℝ, ContDiff ℝ 1 w ∧ (∀ z, fderiv ℝ w z = streamForm u₁ u₂ z) ∧ diskMean w 0 1 = 0 := by
  let u₁ := fun z => (u z).re
  let u₂ := fun z => (u z).im
  let b := (smoothingBump n).normed volume
  have h₁ : LocallyIntegrable u₁ := locallyIntegrable_of_compact_memLp
    (fun K hK => (hu K hK).continuousLinearMap_comp Complex.reCLM)
  have h₂ : LocallyIntegrable u₂ := locallyIntegrable_of_compact_memLp
    (fun K hK => (hu K hK).continuousLinearMap_comp Complex.imCLM)
  have hb : IsTestOn univ b := ⟨(smoothingBump n).contDiff_normed,(smoothingBump n).hasCompactSupport_normed,subset_univ _⟩
  apply smooth_streamPrimitive ((smoothed_smooth h₁ n).of_le (by decide)) ((smoothed_smooth h₂ n).of_le (by decide))
  intro z
  rw [smoothed_spatialD h₁,smoothed_spatialD h₂]
  have hh := hdiv _ (test_translate hb (-z))
  simp only [spatialD_translate] at hh
  change -(∫ y, u₁ y*spatialD 1 b (y+(-z))) + -(∫ y, u₂ y*spatialD Complex.I b (y+(-z))) = 0
  linarith

end Muskat.Two
