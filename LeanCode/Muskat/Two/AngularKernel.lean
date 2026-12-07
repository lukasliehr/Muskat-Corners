module

public import Mathlib

@[expose] public section

/-! # Compact continuous kernels on an angular interval -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Muskat.Two
namespace AngularKernel

variable {X E : Type*} [MetricSpace X] [CompactSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Evaluation of a Hilbert vector against a continuous feature vector.
The target norm is the supremum norm on the compact parameter interval. -/
def evaluate (v : C(X,E)) (h : E) : X →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => inner ℝ (v x) h,v.continuous.inner continuous_const⟩

@[simp] theorem evaluate_apply (v : C(X,E)) (h : E) (x : X) : evaluate v h x = inner ℝ (v x) h := rfl

def evaluateLinear (v : C(X,E)) : E →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun := evaluate v
  map_add' h k := by ext x; exact inner_add_right ..
  map_smul' a h := by ext x; simpa using real_inner_smul_right (v x) h a

def evaluateOperator (v : C(X,E)) : E →L[ℝ] (X →ᵇ ℝ) :=
  (evaluateLinear v).mkContinuous ‖v‖ (fun h =>
    (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
      (fun x => (abs_real_inner_le_norm (v x) h).trans (mul_le_mul_of_nonneg_right (v.norm_coe_le_norm x) (norm_nonneg _))))

@[simp] theorem evaluateOperator_apply (v : C(X,E)) (h : E) (x : X) : evaluateOperator v h x = inner ℝ (v x) h := rfl

theorem evaluate_compact (v : C(X,E)) : IsCompactOperator (evaluateOperator v) := by
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall (evaluateOperator v).toLinearMap zero_lt_one).mpr
  apply BoundedContinuousFunction.arzela_ascoli (closedBall 0 ‖v‖) (isCompact_closedBall _ _)
  · rintro f x ⟨h,hh,rfl⟩
    apply mem_closedBall_zero_iff.mpr
    exact (abs_real_inner_le_norm (v x) h).trans (by simpa using mul_le_mul (v.norm_coe_le_norm _) (mem_closedBall_zero_iff.mp hh) (norm_nonneg _) (norm_nonneg v))
  · intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := Metric.continuousAt_iff.mp (v.continuousAt (x := x)) ε hε
    refine ⟨δ,hδ,fun y hy f => ?_⟩
    obtain ⟨_,h,hh,rfl⟩ := f
    change |inner ℝ (v x) h - inner ℝ (v y) h| < ε
    rw [← inner_sub_left]
    apply (abs_real_inner_le_norm _ _).trans_lt
    have H' := H hy
    rw [dist_eq_norm,norm_sub_rev] at H'
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hh)).trans_lt H'

variable [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous real kernel, viewed as an operator on weighted `L²`. -/
def kernelFeature (k : C(X×X,ℝ)) : C(X,Lp ℝ 2 μ) :=
  ⟨fun x => ContinuousMap.toLp 2 μ ℝ (k.curry x), (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).continuous.comp k.curry.continuous⟩

def operator (k : C(X×X,ℝ)) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (BoundedContinuousFunction.toLp 2 μ ℝ).comp (evaluateOperator (kernelFeature μ k))

theorem operator_compact (k : C(X×X,ℝ)) : IsCompactOperator (operator μ k) :=
  (evaluate_compact (kernelFeature μ k)).clm_comp (BoundedContinuousFunction.toLp 2 μ ℝ)

theorem representative (k : C(X×X,ℝ)) (h : Lp ℝ 2 μ) (x : X) :
    evaluateOperator (kernelFeature μ k) h x = ∫ y, k (x,y)*h y ∂μ := by
  rw [evaluateOperator_apply,L2.inner_def]
  apply integral_congr_ae
  have H := ContinuousMap.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (k.curry x)
  filter_upwards [H] with y hy
  change inner ℝ ((ContinuousMap.toLp 2 μ ℝ (k.curry x)) y) (h y) = _
  rw [hy,Real.inner_apply]; rfl

theorem coe_operator (k : C(X×X,ℝ)) (h : Lp ℝ 2 μ) :
    (operator μ k h : X → ℝ) =ᵐ[μ] fun x => ∫ y, k (x,y)*h y ∂μ := by
  apply (BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := μ) (𝕜 := ℝ) (evaluateOperator (kernelFeature μ k) h)).trans
  exact Eventually.of_forall (representative μ k h)

/-- Symmetry of a continuous real kernel is symmetry of the compact operator. -/
theorem symmetric {k : C(X×X,ℝ)} (hk : ∀ x y, k (x,y) = k (y,x)) :
    (operator μ k).IsSymmetric := by
  intro f g
  rw [L2.inner_def,L2.inner_def]
  have fi := integrableOn_Lp_of_measure_ne_top f (s := univ) (by norm_num) (measure_ne_top μ _)
  have gi := integrableOn_Lp_of_measure_ne_top g (s := univ) (by norm_num) (measure_ne_top μ _)
  rw [integrableOn_univ] at fi gi
  let H (p : X×X) := k p*f p.2*g p.1
  have hi : Integrable H (μ.prod μ) := by
    have hfg := gi.norm.mul_prod fi.norm
    apply (hfg.const_mul ‖k‖).mono' ?_ (ae_of_all _ ?_)
    · exact ((k.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f).comp_snd).mul (Lp.aestronglyMeasurable g).comp_fst)
    · intro p
      change ‖k p*f p.2*g p.1‖ ≤ ‖k‖*(_*_)
      rw [norm_mul,norm_mul]
      nlinarith only [mul_le_mul_of_nonneg_right (k.norm_coe_le_norm p) (mul_nonneg (norm_nonneg (f p.2)) (norm_nonneg (g p.1)))]
  calc
    _ = ∫ x, ∫ y, H (x,y) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [coe_operator μ k f] with x hx
      rw [Real.inner_apply]
      change ((operator μ k f) x) * g x = _
      rw [hx,← integral_mul_const]
    _ = ∫ y, ∫ x, H (x,y) ∂μ ∂μ := integral_integral_swap hi
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [coe_operator μ k g] with y hy
      rw [Real.inner_apply]
      change _ = f y * ((operator μ k g) y)
      rw [hy,← integral_const_mul]
      congr 1; funext x; dsimp [H]; rw [hk x y]; ring

end AngularKernel
end Muskat.Two
