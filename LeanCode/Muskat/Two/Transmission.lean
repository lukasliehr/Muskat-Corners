module

public import Muskat.Two.VelocityEquation

@[expose] public section

/-! The two-phase hydraulic pressure in unequal viscosity. The shifted
pressure is a global weak solution, with the reciprocal viscosity as scalar
conductivity. Its full weak gradient is given by the supplied slice velocity. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

def hydraulicSlope {I : Set ℝ} (S : TwoFluid I) : ℝ :=
  (S.ρLower-S.ρUpper)/(S.μLower-S.μUpper)

def pressureShift {I : Set ℝ} (S : TwoFluid I) : ℝ := S.μLower * hydraulicSlope S - S.ρLower

theorem hydraulicSlope_ne_zero {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) :
    hydraulicSlope S ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr S.stable.ne') (sub_ne_zero.mpr hμ)

theorem pressureShift_upper {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) :
    pressureShift S = S.μUpper * hydraulicSlope S - S.ρUpper := by
  have hh : hydraulicSlope S * (S.μLower-S.μUpper) = S.ρLower-S.ρUpper := by
    exact div_mul_cancel₀ _ (sub_ne_zero.mpr hμ)
  dsimp only [pressureShift]
  linarith

theorem phase_shift_identity {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper)
    (t : ℝ) (z : ℂ) :
    phaseValue (S.f t) S.ρLower S.ρUpper z + pressureShift S =
      phaseValue (S.f t) S.μLower S.μUpper z * hydraulicSlope S := by
  by_cases h : z.im < S.f t z.re
  · simp [phaseValue,h,pressureShift]
  · simp [phaseValue,h,pressureShift_upper S hμ]

theorem phaseViscosity_pos {I : Set ℝ} (S : TwoFluid I) (t : ℝ) (z : ℂ) :
    0 < phaseValue (S.f t) S.μLower S.μUpper z := by
  unfold phaseValue
  split_ifs
  · exact S.viscosities.1
  · exact S.viscosities.2

/-- Weak derivatives of a locally square-integrable representative, in both
real coordinates of the plane. -/
def WeakSpatialGradient (P : ℂ → ℝ) (G : ℂ → ℂ) : Prop :=
  (∀ K : Set ℂ, IsCompact K → MemLp P 2 (volume.restrict K) ∧ MemLp G 2 (volume.restrict K)) ∧
  ∀ φ : ℂ → ℝ, IsTestOn univ φ →
    (∫ z, P z * spatialD 1 φ z) = -(∫ z, (G z).re * φ z) ∧
    (∫ z, P z * spatialD Complex.I φ z) = -(∫ z, (G z).im * φ z)

/-- The weak homogeneous transmission equation for a gradient G, with scalar
conductivity m, on the whole plane. -/
def ConductiveGradient (m : ℂ → ℝ) (G : ℂ → ℂ) : Prop :=
  ∀ φ : ℂ → ℝ, IsTestOn univ φ → ∫ z, m z * fderiv ℝ φ z (G z) = 0

theorem linear_height_pair {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (e : ℂ) :
    (∫ z, z.im * spatialD e φ z) = -e.im * ∫ z, φ z := by
  have hd := spatialD_test hφ e
  have hi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  have he (z : ℂ) : fderiv ℝ Complex.im z e = e.im :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L e) Complex.imCLM.hasFDerivAt.fderiv
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := Complex.im) (g := φ) (v := e)
    (μ := volume) (by simp_rw [he]; exact hi.const_mul _)
    ((Complex.continuous_im.mul hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left)
    ((Complex.continuous_im.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun z _ => Complex.imCLM.differentiableAt) (fun z _ => hφ.1.differentiable (by simp) z)
  simpa only [he,spatialD,integral_const_mul,neg_mul] using hh

/-- At each slice the shifted pressure has a measured local H¹ gradient and
solves the homogeneous reciprocal-viscosity equation. This is obtained before
choosing any stream or making a pointwise trace assumption. -/
theorem hydraulicPressure {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (hμ : S.μLower ≠ S.μUpper) :
    let μ := phaseValue (S.f t) S.μLower S.μUpper
    let G := fun z : ℂ => -(μ z) • (S.u t z+(hydraulicSlope S) • Complex.I)
    ∃ P : ℂ → ℝ, IsDarcyField (S.f t) S.μLower S.μUpper S.ρLower S.ρUpper P (S.u t) ∧
      WeakSpatialGradient (fun z => P z-pressureShift S*z.im) G ∧ ConductiveGradient (fun z => (μ z)⁻¹) G := by
  classical
  obtain ⟨P,hP⟩ := S.darcy t ht
  obtain ⟨L,hL⟩ := S.lipschitz
  let μ := phaseValue (S.f t) S.μLower S.μUpper
  let ρ := phaseValue (S.f t) S.ρLower S.ρUpper
  let b := hydraulicSlope S
  let c := pressureShift S
  let G := fun z : ℂ => -(μ z) • (S.u t z+b • Complex.I)
  refine ⟨P,hP,⟨?_,?_⟩,?_⟩
  · intro K hK
    obtain ⟨hk,hu⟩ := hP.1 K hK
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have him : MemLp Complex.im 2 (volume.restrict K) := by
      obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
      apply MemLp.of_bound Complex.continuous_im.aestronglyMeasurable M
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz
      exact hM z hz
    have hv : MemLp (fun z => S.u t z+b • Complex.I) 2 (volume.restrict K) := hu.add (memLp_const _)
    have hD := (isOpen_below (hL _ ht).continuous).measurableSet
    have hi := MemLp.piecewise hD.nullMeasurableSet ((hv.const_smul (-S.μLower)).restrict _) ((hv.const_smul (-S.μUpper)).restrict _)
    refine ⟨hk.sub (him.const_mul _),?_⟩
    apply hi.ae_eq
    filter_upwards with z
    by_cases hz : z.im < S.f t z.re <;> simp [b,phaseValue,below,Set.piecewise,hz]
  · intro φ hφ
    have h₁ := (hP.2 φ hφ).1 (1:ℂ)
    have h₂ := (hP.2 φ hφ).1 Complex.I
    simp only [Complex.inner,one_mul,Complex.conj_re,Complex.one_im,mul_zero,add_zero] at h₁
    simp [Complex.inner,Complex.mul_re] at h₂
    have hG₁ (z : ℂ) : (G z).re = -(μ z*(S.u t z).re) := by simp [G,Complex.real_smul]
    have hG₂ (z : ℂ) : (G z).im = -(μ z*(S.u t z).im+ρ z+c) := by
      have hh := phase_shift_identity S hμ t z
      change ρ z+c = μ z*b at hh
      simp only [G,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
        Complex.I_re,Complex.add_im,mul_one,mul_zero,zero_mul,add_zero]
      rw [mul_add]; linarith
    have hpL : LocallyIntegrable P := by
      rw [locallyIntegrable_iff]
      intro K hK
      letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
      exact (hP.1 _ hK).1.integrable (by norm_num)
    have hlin (e : ℂ) : (∫ z : ℂ, (P z-c*z.im)*spatialD e φ z) =
        (∫ z, P z*spatialD e φ z) + (c*e.im)*(∫ z, φ z) := by
      have hd := spatialD_test hφ e
      have hi₁ : Integrable (fun z => P z*spatialD e φ z) :=
        hpL.integrable_smul_right_of_hasCompactSupport hd.1.continuous hd.2.1
      have hi₂ : Integrable (fun z : ℂ => z.im*spatialD e φ z) :=
        (Complex.continuous_im.mul hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left
      simp only [sub_mul,mul_assoc,integral_sub hi₁ (hi₂.const_mul _),integral_const_mul,linear_height_pair hφ]
      ring
    change (∫ z, (P z-c*z.im)*spatialD 1 φ z) = -(∫ z, (G z).re*φ z) ∧
      (∫ z, (P z-c*z.im)*spatialD Complex.I φ z) = -(∫ z, (G z).im*φ z)
    constructor
    · simp only [hlin,hG₁,Complex.one_im,mul_zero,zero_mul,add_zero,neg_mul,integral_neg,neg_neg]
      exact h₁
    · have hflux : LocallyIntegrable (fun z => μ z*(S.u t z).im + ρ z) := by
        obtain ⟨_,hK,_⟩ := darcyComponents S ht
        rw [locallyIntegrable_iff]; intro K hh
        letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hh.measure_lt_top.ne
        exact (hK _ hh).2.2.2.integrable (by norm_num)
      have hi : Integrable (fun z => (μ z*(S.u t z).im+ρ z)*φ z) :=
        hflux.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1
      have htest := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
      have he (z : ℂ) : (G z).im*φ z = -((μ z*(S.u t z).im+ρ z)*φ z+c*φ z) := by
        rw [hG₂]; ring
      simp only [hlin,Complex.I_im,mul_one,he,integral_neg,neg_neg,
        integral_add hi (htest.const_mul c),integral_const_mul]
      exact congrArg (· + c*(∫ z, φ z)) h₂
  · intro φ hφ
    have hd := (hP.2 φ hφ).2
    have hi := spatialD_test hφ Complex.I
    have htest := hi.1.continuous.integrable_of_hasCompactSupport (μ := volume) hi.2.1
    have hu : Integrable (fun z => fderiv ℝ φ z (S.u t z)) := by
      obtain ⟨_,hK,_⟩ := S.darcy t ht
      apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
      · letI : IsFiniteMeasure (volume.restrict (tsupport φ)) := isFiniteMeasure_restrict.mpr hφ.2.1.isCompact.measure_lt_top.ne
        have hI := ((hK _ hφ.2.1).2.integrable (by norm_num)).norm
        obtain ⟨B,hB⟩ := (hφ.2.1.fderiv ℝ).exists_bound_of_continuous (hφ.1.continuous_fderiv (by simp))
        apply (hI.const_mul B).mono'
        · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
            ((hφ.1.continuous_fderiv (by simp)).aestronglyMeasurable.prodMk (hK _ hφ.2.1).2.aestronglyMeasurable)
        · exact .of_forall fun z => ((fderiv ℝ φ z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
      · intro z hz
        by_contra hn
        exact hz (by simp [fderiv_of_notMem_tsupport ℝ hn])
    have he (z : ℂ) : (μ z)⁻¹*fderiv ℝ φ z (G z) =
        -(fderiv ℝ φ z (S.u t z)+b*spatialD Complex.I φ z) := by
      have hm : μ z ≠ 0 := (phaseViscosity_pos S t z).ne'
      simp only [G,map_smul,smul_eq_mul,map_add,spatialD]
      field_simp [hm]
    change (∫ z, (μ z)⁻¹*fderiv ℝ φ z (G z)) = 0
    simp only [he,integral_neg,integral_add hu (htest.const_mul _),integral_const_mul,
      integral_partial_zero hφ,hd,mul_zero,add_zero,neg_zero]

end Muskat.Two
