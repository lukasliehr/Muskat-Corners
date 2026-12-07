module

public import Muskat.Two.SpatialDifferences

@[expose] public section

/-! The origin-normalized, continuous hydraulic coordinate and its
physical stream, constructed from every supplied unequal-viscosity slice. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

def viscosityAt {I : Set ℝ} (S : TwoFluid I) (t : ℝ) := phaseValue (S.f t) S.μLower S.μUpper

def hydraulicGradient {I : Set ℝ} (S : TwoFluid I) (t : ℝ) (z : ℂ) : ℂ :=
  ⟨hydraulicSlope S+(S.u t z).im,-(S.u t z).re⟩

def horizontalField (b : ℝ) : ℂ → ℂ := fun _ => b

theorem horizontalField_memLp (b : ℝ) {K : Set ℂ} (hK : IsCompact K) : MemLp (horizontalField b) 2 (volume.restrict K) := by
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact memLp_const _

theorem physicalGradient_formula {I : Set ℝ} (S : TwoFluid I) (t : ℝ) (z : ℂ) :
    (hydraulicGradient S t-horizontalField (hydraulicSlope S)) z = -Complex.I*S.u t z := by
  apply Complex.ext <;> simp [hydraulicGradient,horizontalField,Complex.mul_re,Complex.mul_im]

theorem viscosityAt_measurable {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I) : Measurable (viscosityAt S t) :=
  measurable_phase ((S.lipschitz.choose_spec t ht).continuous) _ _

structure HydraulicState {I : Set ℝ} (S : TwoFluid I) (t : ℝ) where
  stream : ℂ → ℝ
  conjugate : ℂ → ℝ
  stream_cont : Continuous stream
  conjugate_cont : Continuous conjugate
  stream_zero : stream 0 = 0
  conjugate_zero : conjugate 0 = 0
  stream_gradient : WeakSpatialGradient stream (hydraulicGradient S t)
  conjugate_gradient : WeakSpatialGradient conjugate (conjugateGradient (viscosityAt S t) (hydraulicGradient S t))
  stream_equation : ConductiveGradient (viscosityAt S t) (hydraulicGradient S t)
  conjugate_equation : ConductiveGradient (fun z => (viscosityAt S t z)⁻¹) (conjugateGradient (viscosityAt S t) (hydraulicGradient S t))

theorem exists_hydraulicState {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) {t : ℝ} (ht : t ∈ I) :
    Nonempty (HydraulicState S t) := by
  obtain ⟨w,_,_,_,_,hU,hC,_,_⟩ := hydraulicPair S ht hμ
  have hm := viscosityAt_measurable S ht
  have hL := lt_min S.viscosities.1 S.viscosities.2
  have hM := S.viscosities.1.trans_le (le_max_left S.μLower S.μUpper)
  have he := phase_range (S.f t) S.μLower S.μUpper
  obtain ⟨_,_,_,_,hrep⟩ := streamHolder hL hM
  have hh := hrep hU hC hm he
  let u := continuousRepresentative (fun z : ℂ => hydraulicSlope S*z.re+w z)
  obtain ⟨v,hv,hvG,hvC⟩ := conjugate_exists hU hC hm hL he
  exact ⟨⟨fun z => u z-u 0,fun z => v z-v 0,hh.1.sub continuous_const,hv.sub continuous_const,
    sub_self _,sub_self _,hh.2.2.1.sub_const _,hvG.sub_const _,hC,hvC⟩⟩

def hydraulicState {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : I) :=
  Classical.choice (exists_hydraulicState S hμ t.property)

def HydraulicState.physical {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (H : HydraulicState S t) :=
  fun z : ℂ => H.stream z-hydraulicSlope S*z.re

theorem HydraulicState.physical_gradient {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (H : HydraulicState S t) :
    WeakSpatialGradient H.physical (fun z => -Complex.I*S.u t z) := by
  have h := H.stream_gradient.add_horizontal (-hydraulicSlope S)
  have he (z : ℂ) : (-(hydraulicSlope S):ℝ)*z.re + H.stream z = H.physical z := by dsimp [physical]; ring
  have hD (z : ℂ) : ((-(hydraulicSlope S):ℝ):ℂ) + hydraulicGradient S t z = -Complex.I*S.u t z := by
    rw [← physicalGradient_formula]
    simp [horizontalField,sub_eq_add_neg,add_comm]
  simpa only [he,hD] using h

/-- The dissipative bound on open balls is unchanged by closure. -/
theorem integral_closedBall_eq_ball (x : ℂ) (R : ℝ) (f : ℂ → ℝ) :
    (∫ z in closedBall x R,f z) = ∫ z in ball x R,f z := by
  apply setIntegral_congr_set
  have he : ∀ᵐ z : ℂ, z ∉ sphere x R := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using Measure.addHaar_sphere (volume : Measure ℂ) x R
  filter_upwards [he] with z hz
  apply propext
  change dist z x ≤ R ↔ dist z x < R
  exact ⟨fun h => h.lt_of_ne (show dist z x ≠ R from hz),fun h => h.le⟩

def sliceDissipation {I : Set ℝ} (S : TwoFluid I) (t R : ℝ) :=
  ∫ z in closedBall (0:ℂ) R, viscosityAt S t z * ‖S.u t z‖^2

def DissipationBound {I : Set ℝ} (S : TwoFluid I) (a M t : ℝ) := ∀ R ≥ 1, sliceDissipation S t R ≤ M*R^(2*a)

theorem dissipation_cover {I : Set ℝ} (S : TwoFluid I) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ t ∈ I, ∃ M ≥ 0, DissipationBound S a M t := by
  obtain ⟨a,ha,ha',h⟩ := S.dissipation
  refine ⟨a,ha,ha',?_⟩
  intro t ht
  obtain ⟨M,hM⟩ := h t ht
  refine ⟨|M|,abs_nonneg _,?_⟩
  intro R hR
  rw [sliceDissipation,integral_closedBall_eq_ball]
  exact (hM R hR).trans (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.rpow_nonneg (zero_le_one.trans hR) _))

end Muskat.Two
