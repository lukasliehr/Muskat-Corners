module

public import Muskat.Two.WeightedTest

@[expose] public section

/-! Local energy inequality and scale-uniform disk cutoffs. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace Muskat.Two

theorem compact_memLp_top_continuous {k : ℂ → ℝ} (hk : Continuous k) {K : Set ℂ} (hK : IsCompact K) :
    MemLp k ⊤ (volume.restrict K) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hk.continuousOn
  apply memLp_top_of_bound hk.aestronglyMeasurable C
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz using hC z hz

/-- Caccioppoli's inequality for every measurable, uniformly positive
scalar conductivity and every compact smooth cutoff. No continuity of the
weak solution or of the conductivity is assumed. -/
theorem caccioppoli {w : ℂ → ℝ} {D : ℂ → ℂ} {c : ℂ → ℝ}
    (hw : WeakSpatialGradient w D) (hc : ConductiveGradient c D) (hcm : Measurable c)
    {l M : ℝ} (hl : 0 < l) (hbound : ∀ z, l ≤ c z ∧ c z ≤ M)
    {η : ℂ → ℝ} (hη : IsTestOn univ η) (m : ℝ) :
    l * (∫ z in tsupport η, η z^2 * ((D z).re^2+(D z).im^2)) ≤
      4*M*(∫ z in tsupport η, (w z-m)^2 * ((spatialD 1 η z)^2+(spatialD Complex.I η z)^2)) := by
  let K := tsupport η
  let μ := (volume : Measure ℂ).restrict K
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hη.2.1.isCompact.measure_lt_top.ne
  let X := fun z => (D z).re
  let Y := fun z => (D z).im
  let A := spatialD 1 η
  let B := spatialD Complex.I η
  let E (z : ℂ) := η z^2*((X z)^2+(Y z)^2)
  let V (z : ℂ) := (w z-m)^2*((A z)^2+(B z)^2)
  let J (z : ℂ) := c z*X z*(η z^2*X z+2*η z*A z*(w z-m)) + c z*Y z*(η z^2*Y z+2*η z*B z*(w z-m))
  have hnon (z : ℂ) : 0 < c z := hl.trans_le (hbound z).1
  have hcM (z : ℂ) : |c z| ≤ M := by rw [abs_of_pos (hnon z)]; exact (hbound z).2
  have hJ0 : (∫ z, J z ∂μ) = 0 := conductive_cutoff_identity hw hc hcm hcM hη m
  have hX : MemLp X 2 μ := (hw.1 K hη.2.1).2.continuousLinearMap_comp Complex.reCLM
  have hY : MemLp Y 2 μ := (hw.1 K hη.2.1).2.continuousLinearMap_comp Complex.imCLM
  have hW : MemLp (fun z => w z-m) 2 μ := (hw.1 K hη.2.1).1.sub (memLp_const m)
  have hcA : Continuous A := (spatialD_test hη 1).1.continuous
  have hcB : Continuous B := (spatialD_test hη Complex.I).1.continuous
  have hη₂ : MemLp (fun z => η z^2) ⊤ μ := compact_memLp_top_continuous (hη.1.continuous.pow 2) hη.2.1
  have hμ : MemLp c ⊤ μ := memLp_top_of_bound hcm.aestronglyMeasurable M (.of_forall hcM)
  have hE : Integrable E μ :=
    ((hη₂.fun_mul (memLp_one_iff_integrable.mpr (hX.integrable_sq.add hY.integrable_sq)) : MemLp _ 1 μ).integrable (by norm_num))
  have hT : MemLp (fun z => (A z)^2+(B z)^2) ⊤ μ :=
    compact_memLp_top_continuous ((hcA.pow 2).add (hcB.pow 2)) hη.2.1
  have hV : Integrable V μ := by
    have hh := (hT.fun_mul (memLp_one_iff_integrable.mpr hW.integrable_sq) : MemLp _ 1 μ).integrable (by norm_num)
    simpa only [V,mul_comm ((A _)^2+(B _)^2)] using hh
  have hterm {x g : ℂ → ℝ} (hx : MemLp x 2 μ) (hg : Continuous g) :
      Integrable (fun z => c z*x z*(η z^2*x z+2*η z*g z*(w z-m))) μ := by
    have h₁ := hη₂.fun_mul hx (r := 2)
    have h₂ := (compact_memLp_top_continuous (((continuous_const (y := (2:ℝ))).mul hη.1.continuous).mul hg) hη.2.1).fun_mul hW (r := 2)
    exact (((hμ.fun_mul hx (r := 2)).fun_mul (h₁.add h₂) : MemLp _ 1 μ).integrable (by norm_num))
  have hJ : Integrable J μ := (hterm hX hcA).add (hterm hY hcB)
  have hpt (z : ℂ) : l*E z ≤ 2*J z+(4*M)*V z := by
    have hE' : 0 ≤ E z := mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have hV' : 0 ≤ V z := mul_nonneg (sq_nonneg _) (add_nonneg (sq_nonneg _) (sq_nonneg _))
    have he := mul_le_mul_of_nonneg_right (hbound z).1 hE'
    have hv := mul_le_mul_of_nonneg_right (hbound z).2 hV'
    have hsq₁ := mul_nonneg (hnon z).le (sq_nonneg (η z*X z+2*A z*(w z-m)))
    have hsq₂ := mul_nonneg (hnon z).le (sq_nonneg (η z*Y z+2*B z*(w z-m)))
    dsimp only [E,V,J] at he hv ⊢
    nlinarith
  have h := integral_mono (hE.const_mul l) ((hJ.const_mul 2).add (hV.const_mul (4*M))) hpt
  dsimp only [Pi.add_apply] at h
  simp only [integral_add (hJ.const_mul 2) (hV.const_mul (4*M)),integral_const_mul,hJ0,mul_zero,zero_add] at h
  exact h

end Muskat.Two
