module

public import Muskat.Two.AngularBasis

@[expose] public section

/-! # The constant angular mode and full weighted Parseval identity -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric unitInterval Submodule
open scoped ENNReal NNReal Topology

namespace Muskat.Two.AngularInverse

variable (μ ν : Measure I) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ]
  [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure]

theorem constantOne_ne : constantOne μ ≠ 0 := by
  intro hn
  have H := L2.inner_indicatorConstLp_one_indicatorConstLp_one (𝕜:=ℝ) (μ:=μ)
    MeasurableSet.univ MeasurableSet.univ (measure_ne_top μ _) (measure_ne_top μ _)
  change inner ℝ (constantOne μ) (constantOne μ) = _ at H
  rw [hn,inner_zero_left] at H
  simp only [inter_self] at H
  exact (ENNReal.toReal_pos (isOpen_univ.measure_ne_zero μ univ_nonempty) (measure_ne_top μ _)).ne' H.symm

def fullVector : Option (BasisIndex μ ν) → Space μ
  | none => ‖constantOne μ‖⁻¹ • constantOne μ
  | some i => eigenvector μ ν i

theorem fullVector_orthonormal : Orthonormal ℝ (fullVector μ ν) := by
  classical
  constructor
  · intro j;cases j with
    | none => simp [fullVector,norm_smul,norm_ne_zero_iff.mpr (constantOne_ne μ)]
    | some i => exact eigenvector_norm μ ν i
  · intro i j h
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some j =>
        change inner ℝ (_ • constantOne μ) (eigenvector μ ν j : Space μ) = 0
        rw [real_inner_smul_left,Submodule.mem_orthogonal_singleton_iff_inner_right.mp (eigenvector μ ν j).2,mul_zero]
    | some i =>
      cases j with
      | none =>
        change inner ℝ (eigenvector μ ν i : Space μ) (_ • constantOne μ) = 0
        rw [real_inner_smul_right,Submodule.mem_orthogonal_singleton_iff_inner_left.mp (eigenvector μ ν i).2,mul_zero]
      | some j => exact (eigenvector_orthonormal μ ν).2 (fun hij => h (hij ▸ rfl))

theorem fullVector_complete : (span ℝ (range (fullVector μ ν)))ᗮ=⊥ := by
  apply le_antisymm _ bot_le
  intro f hf
  have hh (i : Option (BasisIndex μ ν)) : inner ℝ (fullVector μ ν i) f = 0 :=
    hf _ (subset_span (mem_range_self i))
  have hf₀ : f ∈ MeanZero μ := by
    apply Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
    have H := hh none
    change inner ℝ (_ • constantOne μ) f=0 at H
    simpa [real_inner_smul_left,norm_ne_zero_iff.mpr (constantOne_ne μ)] using H
  let g : MeanZero μ := ⟨f,hf₀⟩
  have H := parseval μ ν g
  simp only [show ∀ i,inner ℝ (eigenvector μ ν i) g = 0 from fun i => hh (some i),zero_pow (by decide : 2 ≠ 0),tsum_zero] at H
  have gz : g=0 := norm_eq_zero.mp (by nlinarith only [H,norm_nonneg g])
  exact congrArg Subtype.val gz

/-- An orthonormal angular Hilbert basis with the unit constant represented
by `none`, and the positive eigenmodes by `some i`. -/
def fullBasis : HilbertBasis (Option (BasisIndex μ ν)) ℝ (Space μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (fullVector_orthonormal μ ν) (fullVector_complete μ ν)

@[simp] theorem fullBasis_apply (i : Option (BasisIndex μ ν)) : fullBasis μ ν i=fullVector μ ν i := by
  change (HilbertBasis.mkOfOrthogonalEqBot _ _ : HilbertBasis _ ℝ _) i = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem full_parseval (f : Space μ) :
    ∑' i : Option (BasisIndex μ ν), inner ℝ (fullVector μ ν i) f ^2 = ‖f‖^2 := by
  simpa only [real_inner_comm f,fullBasis_apply,← sq,real_inner_self_eq_norm_sq] using
    (fullBasis μ ν).tsum_inner_mul_inner f f

end Muskat.Two.AngularInverse
