module

public import Muskat.Two.AngularPeriodic
public import Muskat.Two.AngularProjection

@[expose] public section

/-! # The complete cone spectrum in physical angular coordinates -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology

namespace Muskat.Two.AngularCone
open AngularInverse AngularRadial
variable (C : AngularCone)

abbrev streamMeasure := (C.weights false).measure
abbrev conjugateMeasure := (C.weights true).measure
abbrev Index := BasisIndex C.streamMeasure C.conjugateMeasure
abbrev eigen (i : C.Index) := eigenvector C.streamMeasure C.conjugateMeasure i

def frequency (i : C.Index) := (Real.sqrt i.1)⁻¹

theorem frequency_pos (i : C.Index) : 0 < C.frequency i :=
  inv_pos.mpr (Real.sqrt_pos.mpr (eigenvector_value_pos ..))

theorem frequency_square (i : C.Index) : C.frequency i^2*i.1 = 1 := by
  have H := eigenvector_value_pos C.streamMeasure C.conjugateMeasure i
  rw [frequency,inv_pow,Real.sq_sqrt H.le,inv_mul_cancel₀ H.ne']

theorem finite_frequencies (P : ℝ) : {i : C.Index | C.frequency i ≤ P}.Finite := by
  let R := max P 1
  have hr : 0 < R := zero_lt_one.trans_le (le_max_right ..)
  apply (finite_above C.streamMeasure C.conjugateMeasure (d:=1/R^2) (by positivity)).subset
  intro i hi
  change 1/R^2 ≤ i.1
  have hv := eigenvector_value_pos C.streamMeasure C.conjugateMeasure i
  have hh : C.frequency i ≤ R := hi.trans (le_max_left ..)
  apply (div_le_iff₀ (sq_pos_of_pos hr)).mpr
  rw [← C.frequency_square i]
  nlinarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (C.frequency_pos i).le hh 2) hv.le]

theorem theta_le_split {x : I} : C.theta x ≤ C.lowerAngle ↔ x ≤ C.splitPoint := by
  rw [← C.theta_split]
  change -C.lowerAngle+2*π*(x:ℝ) ≤ -C.lowerAngle+2*π*(C.splitPoint:ℝ) ↔ _
  rw [add_le_add_iff_left,mul_le_mul_iff_right₀ Real.two_pi_pos];rfl

theorem exists_eigen_transfer (i : C.Index) :
    ∃ Q : C.Transfer (C.frequency i),
      ((C.eigen i : Space C.streamMeasure) : I → ℝ) =ᵐ[C.streamMeasure]
        fun t => (Q.value (C.theta t)).re := by
  obtain ⟨a,b,A,B,ha,hap,hbp,hl,hr⟩ := C.eigen_arcs (C.frequency_square i) (C.eigen i)
    (Module.End.mem_eigenspace_iff.mp (eigenvector_mem C.streamMeasure C.conjugateMeasure i))
  have hl' := hl C.splitPoint le_rfl
  have hr' := hr C.splitPoint le_rfl
  have seam := hl'.symm.trans hr'
  rw [C.theta_split] at seam
  have h₀ := hl 0 unitInterval.nonneg'
  have h₁ := hr 1 unitInterval.le_one'
  simp only [show ((0:I):ℝ)=0 by rfl,show ((1:I):ℝ)=1 by rfl,theta_zero,theta_one,hap,hbp] at h₀ h₁
  let Q : C.Transfer (C.frequency i) := ⟨(A,B),seam,h₀.symm.trans h₁⟩
  refine ⟨Q,ha.trans (.of_forall fun t => ?_)⟩
  change a t = (Q.value (C.theta t)).re
  rcases le_total t C.splitPoint with h|h
  · rw [Q.value_left (C.theta_le_split.mpr h)]
    exact congrArg Complex.re (hl t h)
  · have hh : C.lowerAngle ≤ C.theta t := by
      rcases h.eq_or_lt with rfl|h
      · rw [C.theta_split]
      · exact le_of_not_ge (fun hn => h.not_ge (C.theta_le_split.mp hn))
    rw [Q.value_right hh]
    exact congrArg Complex.re (hr t h)

def transfer (i : C.Index) := (C.exists_eigen_transfer i).choose

theorem represents (i : C.Index) :
    ((C.eigen i : Space C.streamMeasure) : I → ℝ) =ᵐ[C.streamMeasure]
        fun t => ((C.transfer i).value (C.theta t)).re :=
  (C.exists_eigen_transfer i).choose_spec

theorem theta_continuous : Continuous C.theta := continuous_const.add (continuous_const.mul continuous_id)

def streamFactor {k : ℝ} (Q : C.Transfer k) : C(I,ℝ) :=
  ⟨fun t => (Q.value (C.theta t)).re,
    Complex.continuous_re.comp (Q.value_continuous.comp (C.theta_continuous.comp continuous_subtype_val))⟩

theorem streamFactor_toLp (i : C.Index) :
    ContinuousMap.toLp 2 C.streamMeasure ℝ (C.streamFactor (C.transfer i)) = (C.eigen i : Space C.streamMeasure) := by
  apply Lp.ext
  exact (ContinuousMap.coeFn_toLp (p:=2) (μ:=C.streamMeasure) (𝕜:=ℝ) _).trans (C.represents i).symm

end Muskat.Two.AngularCone
