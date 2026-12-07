module

public import Muskat.One.ChartCollar
public import Muskat.One.FlankTrace
public import Muskat.One.PinGradient

@[expose] public section

/-! # The inward derivative of the rescaled pressure chart -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def scaledEdge (y u : ℝ) : ℂ := (y:ℂ)*C.edgeDerivative (y*u)/(C.rayRadius y : ℂ)

def inwardFlux (y : ℝ) (V : ℂ → ℝ) (u : ℝ) : ℝ :=
  -fderiv ℝ V (C.scaledMap y (u:ℂ)) (Complex.I*C.scaledEdge y u)

theorem scaledEdge_measurable (y : ℝ) : Measurable (C.scaledEdge y) :=
  (measurable_const.mul (C.edgeDerivative_measurable.comp (measurable_const.mul measurable_id))).div_const _

/-- Almost everywhere the scaled boundary parametrization has the actual
derivative used in the physical normal flux. -/
theorem scaledEdge_ae {L : ℝ≥0} (hg : LipschitzWith L g) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ u : ℝ, HasDerivAt (fun v : ℝ => C.scaledMap y (v:ℂ)) (C.scaledEdge y u) u := by
  have H := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hy.ne').ae (C.edgeDerivative_ae hg)
  filter_upwards [H] with u hu
  change HasDerivAt (fun v : ℝ => C.F (v:ℂ)) (C.edgeDerivative (y*u)) (y*u) at hu
  have h := (hu.scomp u ((hasDerivAt_id u).const_mul y)).sub_const (C.F 0)
  have he (v : ℝ) : C.scaledMap y (v:ℂ) = (C.F ((y*v:ℝ):ℂ)-C.F 0)/(C.rayRadius y : ℂ) := by
    simp [scaledMap]
  simp_rw [he]
  simpa [Function.comp_def,scaledEdge,Complex.real_smul,mul_comm] using h.div_const (C.rayRadius y : ℂ)

theorem scaled_vertical_derivative {L : ℝ≥0} (hg : LipschitzWith L g) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ u : ℝ, HasDerivWithinAt (fun t : ℝ => C.scaledMap y (⟨u,-t⟩:ℂ))
      (-(Complex.I*C.scaledEdge y u)) (Ici 0) 0 := by
  filter_upwards [C.scaledEdge_ae hg hy] with u hu
  let G := C.scaledMap y
  let z (t : ℝ) : ℂ := ⟨u,-t⟩
  have he (t : ℝ) : (u:ℂ)-(t:ℂ)*Complex.I = z t := by apply Complex.ext <;> simp [z]
  have dz (t : ℝ) : HasDerivAt z (-Complex.I) t := by
    simp_rw [← funext he]
    simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := t)).mul_const Complex.I).const_sub (u:ℂ)
  have hc : Continuous z := continuous_iff_continuousAt.mpr fun t => (dz t).continuousAt
  have H := normal_derivative_of_boundary_derivative (C.scaledMap_continuous y) (C.scaledMap_analytic hy) hu
  simp_rw [he] at H
  have dt (t : ℝ) (ht : 0 < t) : HasDerivAt (fun r : ℝ => G (z r))
      (-(Complex.I*deriv G (z t))) t := by
    have hg' := ((C.scaledMap_analytic hy) (z t) (neg_lt_zero.mpr ht)).differentiableAt.hasDerivAt
    have h := (hg'.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := z) t (dz t)
    apply h.congr_deriv
    change (-Complex.I)*deriv G (z t) = -(Complex.I*deriv G (z t))
    ring
  apply hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioi 0) (fun t ht => (dt t ht).differentiableAt.differentiableWithinAt)
    (((C.scaledMap_continuous y).comp hc).continuousAt.continuousWithinAt) self_mem_nhdsWithin
  apply (H.const_mul Complex.I).neg.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  exact (dt t ht).deriv.symm

theorem obstacle_normal_limit {L : ℝ≥0} (hg : LipschitzWith L g) {y : ℝ} (hy : 0 < y)
    {e s : ℝ} (he : e ≤ 1/2) {b : RealField} (v : DiskObstacle e s b) :
    ∀ᵐ u : ℝ, ‖C.scaledMap y (u:ℂ)‖ < 5/2 → 0 < v.value (C.scaledMap y (u:ℂ)) →
      Tendsto (fun t : ℝ => (v.value (C.scaledMap y (⟨u,-t⟩:ℂ)) - v.value (C.scaledMap y (u:ℂ)))/t)
        (𝓝[>] 0) (𝓝 (C.inwardFlux y v.value u)) := by
  filter_upwards [C.scaled_vertical_derivative hg hy] with u hu
  intro hR hp
  let p := C.scaledMap y (u:ℂ)
  have hi : e < ‖p‖ := by
    by_contra! h
    have hz := v.boundary p (fun h' => h.not_gt h'.1)
    rw [capLift_inner s (h.trans he)] at hz
    exact hp.ne' hz
  have hh : p ∈ pinDomain e := ⟨hi,hR⟩
  have dv := ((v.regular.differentiableOn (by decide)) _ hh).differentiableAt ((pinDomain e).isOpen.mem_nhds hh)
  have heq : (⟨u,-(0:ℝ)⟩:ℂ) = (u:ℂ) := by apply Complex.ext <;> simp
  have H := dv.hasFDerivAt.comp_hasDerivWithinAt_of_eq 0 hu (by rw [heq])
  have ht := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi 0) (by simp)).mp (H.mono Ioi_subset_Ici_self)
  simpa only [slope_fun_def_field,sub_zero,Function.comp_def,heq,map_neg,p,inwardFlux] using ht

end Muskat.Proof.CornerChart
