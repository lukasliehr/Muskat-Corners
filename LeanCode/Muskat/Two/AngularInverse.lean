module

public import Muskat.Two.AngularKernel

@[expose] public section

/-! # The periodic inverse, factored through centered weighted primitives

The two measures in the factorization are the conductivity and the reciprocal
conductivity times arc length. Their total masses need not agree.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric unitInterval
open scoped ENNReal NNReal Topology BoundedContinuousFunction symmDiff

namespace Muskat.Two.AngularInverse

abbrev Space (μ : Measure I) := Lp ℝ 2 μ

variable (μ ν : Measure I) [IsFiniteMeasure μ] [IsFiniteMeasure ν]

def constantOne : Space μ := indicatorConstLp 2 MeasurableSet.univ (measure_ne_top μ _) 1

abbrev MeanZero := (ℝ ∙ constantOne μ)ᗮ

theorem mem_meanZero {f : Space μ} : f ∈ MeanZero μ ↔ ∫ x, f x ∂μ = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  unfold constantOne
  rw [L2.inner_indicatorConstLp_one,setIntegral_univ]

variable [NullSingletonClass μ]

/-- Initial segments vary continuously in weighted L² for every atomless finite
angular measure. -/
def segment : C(I,Space μ) where
  toFun x := indicatorConstLp 2 (measurableSet_Iic (a := x)) (measure_ne_top μ _) 1
  continuous_toFun := by
    apply continuous_indicatorConstLp_set (by norm_num)
    intro x
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝 x) MeasurableSet.empty
      (fun i => measurableSet_Iic.symmDiff measurableSet_Iic)
    filter_upwards [μ.ae_ne x] with y hy
    rcases lt_or_gt_of_ne hy with h|h
    · filter_upwards [lt_mem_nhds h] with z hz
      simp [Set.mem_symmDiff,mem_Iic,h.le,hz.le]
    · filter_upwards [gt_mem_nhds h] with z hz
      simp [Set.mem_symmDiff,mem_Iic,h.not_ge,hz.not_ge]

def primitive (f : Space μ) : I →ᵇ ℝ := AngularKernel.evaluateOperator (segment μ) f

theorem primitive_apply (f : Space μ) (x : I) : primitive μ f x = ∫ y in Iic x, f y ∂μ := by
  exact L2.inner_indicatorConstLp_one (measurableSet_Iic (a:=x)) (measure_ne_top μ _) f

def integralMap : Space μ →L[ℝ] Space ν :=
  (BoundedContinuousFunction.toLp 2 ν ℝ).comp (AngularKernel.evaluateOperator (segment μ))

theorem integralMap_compact : IsCompactOperator (integralMap μ ν) :=
  (AngularKernel.evaluate_compact (segment μ)).clm_comp (BoundedContinuousFunction.toLp 2 ν ℝ)

theorem coe_integralMap (f : Space μ) : (integralMap μ ν f : I → ℝ) =ᵐ[ν] primitive μ f :=
  BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := ν) (𝕜 := ℝ) (primitive μ f)

def centered : MeanZero μ →L[ℝ] MeanZero ν :=
  (MeanZero ν).orthogonalProjectionOnto.comp ((integralMap μ ν).comp (MeanZero μ).subtypeL)

theorem centered_compact : IsCompactOperator (centered μ ν) :=
  ((integralMap_compact μ ν).comp_clm (MeanZero μ).subtypeL).clm_comp (MeanZero ν).orthogonalProjectionOnto

/-- An indefinite integral vanishing identically determines the input in L². -/
theorem eq_zero_of_primitive_zero {f : Space μ} (h : ∀ x, primitive μ f x = 0) : f = 0 := by
  have hf := integrableOn_Lp_of_measure_ne_top f (s := univ) (by norm_num) (measure_ne_top μ _)
  rw [integrableOn_univ] at hf
  have htotal : ∫ x, f x ∂μ = 0 := by
    simpa [primitive_apply,show Iic (1:I) = univ by ext; simp [unitInterval.le_one']] using h 1
  have gen : (inferInstance : MeasurableSpace I) = MeasurableSpace.generateFrom (range (Iic : I → Set I)) :=
    BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic _)
  have pi : IsPiSystem (range (Iic : I → Set I)) := by
    rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ _
    exact ⟨min a b,Iic_inter_Iic.symm⟩
  apply Lp.ext
  apply EventuallyEq.trans _ (Lp.coeFn_zero _ _ _).symm
  apply ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite
  · intro s hs hμ; exact hf.integrableOn
  · intro s hs hμ
    induction s, hs using MeasurableSpace.induction_on_inter gen pi with
    | empty => simp
    | basic s hs => obtain ⟨x,rfl⟩ := hs; exact (primitive_apply μ f x).symm.trans (h x)
    | compl s hs ih => rw [setIntegral_compl hs hf,htotal,ih (measure_lt_top _ _),sub_zero]
    | iUnion f' hd hm ih => rw [integral_iUnion hm hd hf.integrableOn]; simp [ih]

variable [ν.IsOpenPosMeasure]

theorem centered_injective : Function.Injective (centered μ ν) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  change (MeanZero ν).orthogonalProjectionOnto (integralMap μ ν f) = 0 at hf
  have hc := Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hf
  change integralMap μ ν f ∈ (ℝ ∙ constantOne ν)ᗮᗮ at hc
  rw [Submodule.orthogonal_orthogonal] at hc
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp hc
  have hconst : (fun x : I => r) =ᵐ[ν] primitive μ f := by
    have H := Lp.coeFn_smul r (constantOne ν)
    rw [hr] at H
    have one := indicatorConstLp_coeFn (μ := ν) (p := 2) (c := (1:ℝ)) (hs := MeasurableSet.univ) (hμs := measure_ne_top ν _)
    filter_upwards [H,coe_integralMap μ ν f,one] with x hx hy hz
    change constantOne ν x = _ at hz
    simpa [← hy,hx,hz] 
  have H := Measure.eq_of_ae_eq hconst continuous_const (primitive μ f).continuous
  have r0 := congrFun H (0:I)
  rw [primitive_apply,show Iic (0:I) = {0} by ext x; exact ⟨fun h => le_antisymm h unitInterval.nonneg',fun h => (Set.mem_singleton_iff.mp h).le⟩, Measure.restrict_singleton,measure_singleton,zero_smul,integral_zero_measure] at r0
  apply Subtype.ext
  exact eq_zero_of_primitive_zero μ (fun x => (congrFun H x).symm.trans r0)

/-- The periodic inverse has the factorization B*B on mean-zero data. -/
def inverse : MeanZero μ →L[ℝ] MeanZero μ := (centered μ ν).adjoint.comp (centered μ ν)

theorem inverse_compact : IsCompactOperator (inverse μ ν) :=
  (centered_compact μ ν).clm_comp (centered μ ν).adjoint

theorem inverse_positive : (inverse μ ν).IsPositive :=
  ContinuousLinearMap.isPositive_adjoint_comp_self (centered μ ν)

theorem inverse_injective : Function.Injective (inverse μ ν) := by
  apply (LinearMap.ker_eq_bot (f := (inverse μ ν).toLinearMap)).mp
  exact ((centered μ ν).ker_adjoint_comp_self).trans (LinearMap.ker_eq_bot.mpr (centered_injective μ ν))

theorem complete_eigenspaces :
    (⨆ ev : ℝ, Module.End.eigenspace (inverse μ ν).toLinearMap ev)ᗮ = ⊥ :=
  ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot
    (inverse_compact μ ν) (inverse_positive μ ν).isSymmetric

theorem positive_eigenvalue {ev : ℝ} {f : MeanZero μ}
    (h : Module.End.HasEigenvector (inverse μ ν).toLinearMap ev f) : 0 < ev := by
  have H := h.apply_eq_smul
  have hi := (centered μ ν).adjoint_inner_left f (centered μ ν f)
  change inner ℝ (inverse μ ν f) f = _ at hi
  change inverse μ ν f = ev • f at H
  rw [H,real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at hi
  have hne : centered μ ν f ≠ 0 := fun h0 => h.2 ((centered_injective μ ν) (h0.trans (map_zero _).symm))
  exact pos_of_mul_pos_left (hi.trans_gt (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hne))) (sq_nonneg _)

theorem finite_eigenspace {ev : ℝ} (h : ev ≠ 0) :
    FiniteDimensional ℝ (Module.End.eigenspace (inverse μ ν).toLinearMap ev) :=
  ContinuousLinearMap.finite_dimensional_eigenspace (inverse_compact μ ν) ev h

theorem centered_representative (f : MeanZero μ) :
    ∃ c : ℝ, (((centered μ ν f : MeanZero ν) : Space ν) : I → ℝ) =ᵐ[ν]
      fun x => primitive μ f x-c := by
  let G := integralMap μ ν f
  have H := (MeanZero ν).sub_starProjection_mem_orthogonal G
  change G- (centered μ ν f : Space ν) ∈ (ℝ ∙ constantOne ν)ᗮᗮ at H
  rw [Submodule.orthogonal_orthogonal] at H
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp H
  refine ⟨c,?_⟩
  have H₁ := Lp.coeFn_smul c (constantOne ν)
  rw [hc] at H₁
  have one := indicatorConstLp_coeFn (μ := ν) (p := 2) (c := (1:ℝ)) (hs := MeasurableSet.univ) (hμs := measure_ne_top ν _)
  filter_upwards [H₁,Lp.coeFn_sub G (centered μ ν f : Space ν),coe_integralMap μ ν f,one] with x hx hd hy hz
  change constantOne ν x = _ at hz
  change _ = c*constantOne ν x at hx
  change G x = _ at hy
  simp only [Set.indicator_univ,Pi.one_apply] at hz
  rw [hd,hz,mul_one] at hx
  change G x - _ = c at hx
  linarith

variable [NullSingletonClass ν]

/-- Fubini on the two complementary triangles gives periodic integration by
parts for the centered primitive. -/
theorem adjoint_centered : (centered μ ν).adjoint = -centered ν μ := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).mpr
  intro g f
  rw [ContinuousLinearMap.neg_apply,inner_neg_left]
  change -inner ℝ ((MeanZero μ).orthogonalProjectionOnto (integralMap ν μ g)) f =
    inner ℝ g ((MeanZero ν).orthogonalProjectionOnto (integralMap μ ν f))
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  have fi := integrableOn_Lp_of_measure_ne_top (f : Space μ) (s := univ) (by norm_num) (measure_ne_top μ _)
  have gi := integrableOn_Lp_of_measure_ne_top (g : Space ν) (s := univ) (by norm_num) (measure_ne_top ν _)
  rw [integrableOn_univ] at fi gi
  let H (p : I×I) := if p.1 ≤ p.2 then (f:Space μ) p.1*(g:Space ν) p.2 else 0
  have hm : MeasurableSet {p : I×I | p.1 ≤ p.2} := isClosed_le continuous_fst continuous_snd |>.measurableSet
  have Hi : Integrable H (μ.prod ν) := (fi.mul_prod gi).indicator hm
  have total := (mem_meanZero ν).mp g.2
  calc
    _ = ∫ x, ∫ y, H (x,y) ∂ν ∂μ := by
      rw [L2.inner_def,← integral_neg]
      apply integral_congr_ae
      filter_upwards [coe_integralMap ν μ g] with x hx
      rw [Real.inner_apply,hx,primitive_apply]
      have he : ∫ y, H (x,y) ∂ν = (f:Space μ) x * ∫ y in Ici x,(g:Space ν) y ∂ν := by
        rw [← integral_const_mul,← integral_indicator measurableSet_Ici];rfl
      rw [he,setIntegral_congr_set (Ioi_ae_eq_Ici (μ := ν)).symm,
        ← compl_Iic,setIntegral_compl measurableSet_Iic gi,total];ring
    _ = ∫ y, ∫ x, H (x,y) ∂μ ∂ν := integral_integral_swap Hi
    _ = _ := by
      rw [L2.inner_def]
      apply integral_congr_ae
      filter_upwards [coe_integralMap μ ν f] with y hy
      rw [Real.inner_apply,hy,primitive_apply,mul_comm,← integral_mul_const,← integral_indicator measurableSet_Iic]
      rfl

end Muskat.Two.AngularInverse
