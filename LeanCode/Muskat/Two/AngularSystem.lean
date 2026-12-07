module

public import Muskat.Two.AngularInverse

@[expose] public section

/-! # The angular stream-conjugate system for inverse eigenvectors -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Muskat.Two.AngularInverse

variable (μ ν : Measure I) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ]
  [NullSingletonClass ν] [ν.IsOpenPosMeasure] [μ.IsOpenPosMeasure]

theorem primitive_zero (f : Space μ) : primitive μ f 0 = 0 := by
  rw [primitive_apply,show Iic (0:I) = {0} by ext x; exact ⟨fun h => le_antisymm h unitInterval.nonneg',fun h => (Set.mem_singleton_iff.mp h).le⟩,
    Measure.restrict_singleton,measure_singleton,zero_smul,integral_zero_measure]

theorem primitive_one (f : MeanZero μ) : primitive μ f 1 = 0 := by
  simpa [primitive_apply,show Iic (1:I) = univ by ext; simp [unitInterval.le_one']] using (mem_meanZero μ).mp f.2

/-- An eigenvector and its conjugate have continuous periodic representatives
which solve the first-order angular equations on the whole closed interval. -/
theorem eigen_system {ev k : ℝ} (hk : k^2*ev=1) (f : MeanZero μ)
    (he : inverse μ ν f = ev • f) :
    ∃ a b : C(I,ℝ),
      ((f:Space μ) : I → ℝ) =ᵐ[μ] a ∧
      (((k • centered μ ν f : MeanZero ν) : Space ν) : I → ℝ) =ᵐ[ν] b ∧
      a 1=a 0 ∧ b 1=b 0 ∧
      (∀ x, a x=a 0-k*∫ y in Iic x, b y ∂ν) ∧
      (∀ x, b x=b 0+k*∫ y in Iic x, a y ∂μ) := by
  let g := k • centered μ ν f
  have he' : f = (-k) • centered ν μ g := by
    change (centered μ ν).adjoint (centered μ ν f) = ev • f at he
    rw [adjoint_centered μ ν] at he
    replace he : centered ν μ (centered μ ν f) = -ev • f := by simpa using congrArg Neg.neg he
    simp only [g,map_smul,he,smul_smul]
    rw [show -k*(k* -ev)=1 by nlinarith only [hk],one_smul]
  obtain ⟨c,hc⟩ := centered_representative μ ν f
  obtain ⟨d,hd⟩ := centered_representative ν μ g
  let a : C(I,ℝ) := ⟨fun x => -k*(primitive ν g x-d),continuous_const.mul ((primitive ν g).continuous.sub continuous_const)⟩
  let b : C(I,ℝ) := ⟨fun x => k*(primitive μ f x-c),continuous_const.mul ((primitive μ f).continuous.sub continuous_const)⟩
  have hfa : ((f:Space μ) : I → ℝ) =ᵐ[μ] a := by
    nth_rw 1 [he']
    have hs := Lp.coeFn_smul (-k) (centered ν μ g : Space μ)
    filter_upwards [hd,hs] with x hx hS
    change _ = -k*(primitive ν g x-d)
    rw [← hx];exact hS
  have hgb : ((g:Space ν) : I → ℝ) =ᵐ[ν] b := by
    have hs := Lp.coeFn_smul k (centered μ ν f : Space ν)
    filter_upwards [hc,hs] with x hx hS
    change _ = k*(primitive μ f x-c)
    rw [← hx];exact hS
  refine ⟨a,b,hfa,hgb,?_,?_,?_,?_⟩
  · simp [a,primitive_one,primitive_zero]
  · simp [b,primitive_one,primitive_zero]
  · intro x
    change -k*(primitive ν g x-d) = -k*(primitive ν g 0-d)-_
    rw [primitive_zero,primitive_apply,integral_congr_ae (ae_restrict_of_ae (s:=Iic x) hgb)]
    ring
  · intro x
    change k*(primitive μ f x-c) = k*(primitive μ f 0-c)+_
    rw [primitive_zero,primitive_apply,integral_congr_ae (ae_restrict_of_ae (s:=Iic x) hfa)]
    ring

end Muskat.Two.AngularInverse
