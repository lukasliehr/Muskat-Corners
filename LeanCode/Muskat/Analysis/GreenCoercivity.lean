module

public import Muskat.Analysis.UnclippedGreen
public import Muskat.One.ExteriorCross

@[expose] public section

/-! # Absorbing the mixed term in the exterior energy -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff ComplexConjugate
namespace Muskat.Proof

/-- Integrated form of Young's inequality for the weighted flux. The
rectangle's far-edge condition enters through the given Poincaré bound. -/
theorem absorb_strip_energy {a t K b B s E : ℝ} (ha : 0 < a) (ht : 0 ≤ t) (hK : 0 < K)
    (hsmall : 4*K^2*b^2 ≤ 1/4) {A P X Z : ℂ → ℝ}
    (iA : IntegrableOn A (upperRect (4*a) t)) (iP : IntegrableOn P (upperRect (4*a) t))
    (iX : IntegrableOn X (upperRect (4*a) t)) (iZ : IntegrableOn Z (upperRect (4*a) t))
    (hA : ∀ z ∈ upperRect (4*a) t, 0 ≤ A z) (hP : ∀ z ∈ upperRect (4*a) t, 0 ≤ P z)
    (hpt : ∀ z ∈ upperRect (4*a) t, (A z+P z)/2 ≤ A z+P z+X z + 4*K*(B^2*s^2+Z z))
    (hgreen : (∫ z in upperRect (4*a) t, A z) + (∫ z in upperRect (4*a) t, P z) +
      (∫ z in upperRect (4*a) t, X z) = E)
    (hpoincare : (∫ z in upperRect (4*a) t, Z z) ≤ b^2*K*(∫ z in upperRect (4*a) t, A z)) :
    (∫ z in upperRect (4*a) t, A z+P z) ≤
      4*(E + (4*K*B^2*(volume.real (upperRect (4*a) 0)))*s^2) := by
  let R := upperRect (4*a) t
  let μ := volume.restrict R
  let μ₀ := volume.real (upperRect (4*a) 0)
  have hc := upperRect_compact (4*a) t
  have hc₀ := upperRect_compact (4*a) 0
  have hsub : R ⊆ upperRect (4*a) 0 := fun _ h => ⟨h.1,h.2.1,ht.trans h.2.2.1,h.2.2.2⟩
  have m : volume.real R ≤ μ₀ := measureReal_mono hsub hc₀.measure_ne_top
  have hconst : Integrable (fun _ : ℂ => B^2*s^2) μ := integrableOn_const hc.measure_ne_top
  have ih : Integrable (fun z => A z+P z) μ := iA.add iP
  have ix : Integrable (fun z => A z+P z+X z) μ := ih.add iX
  have iz : Integrable (fun z => B^2*s^2+Z z) μ := hconst.add iZ
  have H := integral_mono_ae (ih.div_const 2) (ix.add (iz.const_mul (4*K)))
    (show ∀ᵐ z ∂μ, (A z+P z)/2 ≤ A z+P z+X z+4*K*(B^2*s^2+Z z) from
      (ae_restrict_iff' hc.measurableSet).mpr (ae_of_all _ hpt))
  change (∫ z, (A z+P z)/2 ∂μ) ≤ ∫ z, A z+P z+X z+4*K*(B^2*s^2+Z z) ∂μ at H
  rw [integral_div,integral_add ix (iz.const_mul _),integral_const_mul,integral_add hconst iZ,
    integral_add ih iX,integral_add iA iP] at H
  have hmeasure : (∫ _ : ℂ, B^2*s^2 ∂μ) = volume.real R*(B^2*s^2) := setIntegral_const ..
  rw [hmeasure,hgreen] at H
  rw [integral_add iA iP]
  have hAn : 0 ≤ ∫ z in R, A z := integral_nonneg_of_ae ((ae_restrict_iff' hc.measurableSet).mpr (ae_of_all _ hA))
  have hPn : 0 ≤ ∫ z in R, P z := integral_nonneg_of_ae ((ae_restrict_iff' hc.measurableSet).mpr (ae_of_all _ hP))
  have hcros := mul_le_mul_of_nonneg_left hpoincare (show 0 ≤ 4*K by positivity)
  have Hsmall := mul_le_mul_of_nonneg_right hsmall hAn
  have Hvol := mul_le_mul_of_nonneg_right m (show 0 ≤ 4*K*B^2*s^2 by positivity)
  dsimp only [μ,R,μ₀] at H Hsmall Hvol hPn
  nlinarith only [H,hcros,Hsmall,Hvol,hPn]

end Muskat.Proof
