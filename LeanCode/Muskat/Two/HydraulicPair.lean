module

public import Muskat.Two.StreamLimit

@[expose] public section

/-! The two homogeneous conductivity equations and conjugacy law for the
hydraulic coordinate. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

theorem linear_x_pair {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (e : ℂ) :
    (∫ z, z.re * spatialD e φ z) = -e.re * ∫ z, φ z := by
  have hd := spatialD_test hφ e
  have hi := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
  have he (z : ℂ) : fderiv ℝ Complex.re z e = e.re :=
    congrArg (fun L : ℂ →L[ℝ] ℝ => L e) Complex.reCLM.hasFDerivAt.fderiv
  have hh := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (f := Complex.re) (g := φ) (v := e)
    (μ := volume) (by simp_rw [he]; exact hi.const_mul _)
    ((Complex.continuous_re.mul hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left)
    ((Complex.continuous_re.mul hφ.1.continuous).integrable_of_hasCompactSupport hφ.2.1.mul_left)
    (fun z _ => Complex.reCLM.differentiableAt) (fun z _ => hφ.1.differentiable (by simp) z)
  simpa only [he,spatialD,integral_const_mul,neg_mul] using hh

/-- Adding the horizontal real-linear function bx shifts the weak gradient
by the constant b without imposing any regularity on the original function. -/
theorem WeakSpatialGradient.add_horizontal {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D) (b : ℝ) :
    WeakSpatialGradient (fun z => b*z.re+w z) (fun z => (b:ℂ)+D z) := by
  refine ⟨?_,?_⟩
  · intro K hK
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    have hc := compact_memLp_of_continuous Complex.continuous_re hK
    exact ⟨(hc.const_mul b).add (hw.1 K hK).1,(memLp_const (b:ℂ)).add (hw.1 K hK).2⟩
  · intro φ hφ
    have hW := locallyIntegrable_of_compact_memLp (fun K hK => (hw.1 K hK).1)
    have hdir (e : ℂ) : (∫ z, (b*z.re+w z)*spatialD e φ z) =
        -(b*e.re)*(∫ z,φ z)+(∫ z,w z*spatialD e φ z) := by
      have hd := spatialD_test hφ e
      have hh : Integrable (fun z : ℂ => z.re*spatialD e φ z) :=
        (Complex.continuous_re.mul hd.1.continuous).integrable_of_hasCompactSupport hd.2.1.mul_left
      have hi : Integrable (fun z => w z*spatialD e φ z) := hW.integrable_smul_right_of_hasCompactSupport hd.1.continuous hd.2.1
      simp only [add_mul,mul_assoc,integral_add (hh.const_mul b) hi,integral_const_mul,linear_x_pair hφ]
      ring
    obtain ⟨h1,h2⟩ := hw.2 φ hφ
    have hf := hφ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hφ.2.1
    have hDx := locallyIntegrable_of_compact_memLp (fun K hK => (hw.1 K hK).2.continuousLinearMap_comp Complex.reCLM)
    have hI : Integrable (fun z => (D z).re*φ z) :=
      hDx.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1
    constructor
    · rw [hdir]
      simp only [Complex.one_re,mul_one,h1,Complex.add_re,Complex.ofReal_re,add_mul,
        integral_add (hf.const_mul b) hI,integral_const_mul]
      ring
    · simpa only [hdir,Complex.I_re,mul_zero,neg_zero,zero_mul,zero_add,Complex.add_im,Complex.ofReal_im] using h2

/-- For distinct viscosities the common pressure and the normalized stream
give a conjugate pair for the two reciprocal scalar conductivities. The
formulas specify every weak-gradient component on the full plane. -/
theorem hydraulicPair {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I) (hμ : S.μLower ≠ S.μUpper) :
    let μ := phaseValue (S.f t) S.μLower S.μUpper
    let G := fun z : ℂ => (⟨hydraulicSlope S+(S.u t z).im,-(S.u t z).re⟩ : ℂ)
    let T := fun z => μ z • (⟨(G z).im,-(G z).re⟩ : ℂ)
    ∃ (w P : ℂ → ℝ), IsDarcyField (S.f t) S.μLower S.μUpper S.ρLower S.ρUpper P (S.u t) ∧
      diskMean w 0 1 = 0 ∧ WeakSpatialGradient w (fun z => ⟨(S.u t z).im,-(S.u t z).re⟩) ∧
      WeakSpatialGradient (fun z => hydraulicSlope S*z.re+w z) G ∧ ConductiveGradient μ G ∧
      WeakSpatialGradient (fun z => P z-pressureShift S*z.im) T ∧ ConductiveGradient (fun z => (μ z)⁻¹) T := by
  obtain ⟨w,hw,hmean⟩ := streamPrimitive S ht
  obtain ⟨P,hP,hshift,hT⟩ := hydraulicPressure S ht hμ
  let μ := phaseValue (S.f t) S.μLower S.μUpper
  let ρ := phaseValue (S.f t) S.ρLower S.ρUpper
  let b := hydraulicSlope S
  let c := pressureShift S
  let G := fun z : ℂ => (⟨b+(S.u t z).im,-(S.u t z).re⟩ : ℂ)
  have heq : (fun z : ℂ => (b:ℂ) + ⟨(S.u t z).im,-(S.u t z).re⟩) = G := by
    funext z; apply Complex.ext <;> simp [G]
  have hψ := hw.add_horizontal b
  rw [heq] at hψ
  have hT' : (fun z : ℂ => -(μ z) • (S.u t z+b • Complex.I)) =
      (fun z => μ z • (⟨(G z).im,-(G z).re⟩ : ℂ)) := by
    funext z; apply Complex.ext <;> simp [G,Complex.real_smul,Complex.mul_re,Complex.mul_im]
    ring
  change WeakSpatialGradient _ (fun z : ℂ => -(μ z) • (S.u t z+b • Complex.I)) at hshift
  change ConductiveGradient _ (fun z : ℂ => -(μ z) • (S.u t z+b • Complex.I)) at hT
  rw [hT'] at hshift hT
  refine ⟨w,P,hP,hmean,hw,hψ,?_,hshift,hT⟩
  intro φ hφ
  have hh := darcyCurl S ht hφ
  change (∫ z, μ z*(S.u t z).re*spatialD Complex.I φ z) =
    ∫ z, (μ z*(S.u t z).im+ρ z)*spatialD 1 φ z at hh
  have hflux : LocallyIntegrable (fun z => μ z*(S.u t z).im+ρ z) := by
    obtain ⟨_,hK,_⟩ := darcyComponents S ht
    exact locallyIntegrable_of_compact_memLp fun K h => (hK K h).2.2.2
  have horiz : LocallyIntegrable (fun z => μ z*(S.u t z).re) := by
    obtain ⟨_,hK,_⟩ := darcyComponents S ht
    exact locallyIntegrable_of_compact_memLp fun K h => (hK K h).2.2.1
  have hi := spatialD_test hφ 1
  have hj := spatialD_test hφ Complex.I
  have hb : Integrable (fun z => (μ z*(S.u t z).im+ρ z)*spatialD 1 φ z) :=
    hflux.integrable_smul_right_of_hasCompactSupport hi.1.continuous hi.2.1
  have ha : Integrable (fun z => μ z*(S.u t z).re*spatialD Complex.I φ z) :=
    horiz.integrable_smul_right_of_hasCompactSupport hj.1.continuous hj.2.1
  have hd := hi.1.continuous.integrable_of_hasCompactSupport (μ := volume) hi.2.1
  have hcomp (z : ℂ) : μ z*fderiv ℝ φ z (G z) =
      (μ z*(S.u t z).im+ρ z)*spatialD 1 φ z - μ z*(S.u t z).re*spatialD Complex.I φ z +
      c*spatialD 1 φ z := by
    have hv : G z = (b+(S.u t z).im) • (1:ℂ) - (S.u t z).re • Complex.I := by
      apply Complex.ext <;> simp [G,Complex.real_smul]
    have hρ := phase_shift_identity S hμ t z
    change ρ z+c = μ z*b at hρ
    rw [hv,map_sub,map_smul,map_smul]
    simp only [spatialD,smul_eq_mul]
    linear_combination -(fderiv ℝ φ z 1)*hρ
  change (∫ z, μ z*fderiv ℝ φ z (G z)) = 0
  have hadd := integral_add (hb.sub ha) (hd.const_mul c)
  simp only [Pi.sub_apply] at hadd
  simp only [hcomp,hadd,integral_sub hb ha,integral_const_mul,integral_partial_zero hφ,
    mul_zero,add_zero,hh,sub_self]

/-- Pointwise bounded-distortion inequality for the weak gradient matrix of
the hydraulic map Φ=(ψ,−Π). -/
theorem hydraulic_distortion {m : ℝ} (hm : 0 < m) (x y : ℝ) :
    let J := x*(m*x)-y*(-m*y)
    0 ≤ J ∧ x^2 + y^2 + (-m*y)^2 + (m*x)^2 ≤ (m+m⁻¹)*J := by
  dsimp only
  constructor
  · nlinarith [mul_nonneg hm.le (sq_nonneg x),mul_nonneg hm.le (sq_nonneg y)]
  · apply le_of_eq
    field_simp [hm.ne']; ring

end Muskat.Two
