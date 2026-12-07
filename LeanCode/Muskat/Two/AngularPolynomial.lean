module

public import Muskat.Two.AngularSpectrum

@[expose] public section

/-! # Finite radial expansion of an entire cone coordinate of polynomial growth -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology Interval

namespace Muskat.Two.AngularCone
open AngularInverse AngularRadial

/-- A log-polar transmission solution on the normalized cone, vanishing at
the vertex and growing at most polynomially in physical radius. -/
structure LogSolution (C : AngularCone) where
  value : ℂ → ℂ
  continuous : Continuous value
  differentiable_left : DifferentiableOn ℂ (fun z => stretch C.lower⁻¹ (value z)) {z | z.im ∈ Ioo (-C.lowerAngle) C.lowerAngle}
  differentiable_right : DifferentiableOn ℂ (fun z => stretch C.upper⁻¹ (value z)) {z | z.im ∈ Ioo C.lowerAngle (2*π-C.lowerAngle)}
  periodic : ∀ t, value (logPoint t (-C.lowerAngle))=value (logPoint t (2*π-C.lowerAngle))
  at_vertex : ∀ θ, Tendsto (fun t => value (logPoint t θ)) atBot (𝓝 0)
  power : ℝ
  power_nonnegative : 0 ≤ power
  growth : ∃ G, ∀ t θ, ‖value (logPoint t θ)‖ ≤ G*(1+Real.exp (power*t))

namespace LogSolution
variable {C : AngularCone} (S : C.LogSolution)

def radial : Solution where
  value := S.value
  continuous := S.continuous
  a := -C.lowerAngle
  b := C.lowerAngle
  c := 2*π-C.lowerAngle
  left := C.lower
  right := C.upper
  left_ne := C.lower_pos.ne'
  right_ne := C.upper_pos.ne'
  ab := by linarith [C.angle_pos]
  bc := by linarith [C.angle_lt,Real.pi_pos]
  analytic_left := S.differentiable_left
  analytic_right := S.differentiable_right
  periodic := S.periodic
  power := S.power
  power_nonnegative := S.power_nonnegative
  growth := S.growth

def streamTrace (t : ℝ) : C(I,ℝ) :=
  ⟨fun x => (C.slice S.value S.continuous t x).re,Complex.continuous_re.comp (C.slice ..).continuous⟩

def field (t : ℝ) : Space C.streamMeasure := ContinuousMap.toLp 2 C.streamMeasure ℝ (S.streamTrace t)

def coefficient (i : C.Index) : ℝ := inner ℝ (C.eigen i : Space C.streamMeasure) (S.field 0)

theorem inner_eq_projection (i : C.Index) (t : ℝ) :
    inner ℝ (C.eigen i : Space C.streamMeasure) (S.field t) =
      S.radial.stream (C.frequency i) (C.transfer i).left (C.transfer i).right t := by
  let Q := C.transfer i
  have H := C.stream_inner S.continuous t (C.frequency i) (a:=C.streamFactor Q)
    (fun x hx => congrArg Complex.re (Q.value_left (C.theta_le_split.mpr hx)))
    (fun x hx => congrArg Complex.re (Q.value_right (by
      rcases hx.eq_or_lt with rfl|hx
      · rw [C.theta_split]
      · exact le_of_not_ge (fun hn => hx.not_ge (C.theta_le_split.mp hn)))))
  apply Eq.trans _ H
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [C.represents i,ContinuousMap.coeFn_toLp (p:=2) (μ:=C.streamMeasure) (𝕜:=ℝ) (S.streamTrace t)] with x he hf
  change inner ℝ ((C.eigen i : Space C.streamMeasure) x) ((ContinuousMap.toLp 2 C.streamMeasure ℝ (S.streamTrace t)) x) = _
  rw [he,hf,Real.inner_apply]; change _ = (S.streamTrace t x)*((C.transfer i).value (C.theta x)).re;ring

theorem coefficient_law (i : C.Index) (t : ℝ) :
    inner ℝ (C.eigen i : Space C.streamMeasure) (S.field t) = Real.exp (C.frequency i*t)*S.coefficient i := by
  rw [coefficient,S.inner_eq_projection,S.inner_eq_projection]
  exact S.radial.stream_law (C.frequency_pos i) (C.transfer i).seam (C.transfer i).periodic t

theorem coefficient_zero {i : C.Index} (hi : S.power < C.frequency i) : S.coefficient i = 0 := by
  rw [coefficient,S.inner_eq_projection]
  exact S.radial.high_stream_zero hi (C.transfer i).seam (C.transfer i).periodic 0

theorem total_law (t : ℝ) : ∫ x, S.streamTrace t x ∂C.streamMeasure = ∫ x,S.streamTrace 0 x ∂C.streamMeasure := by
  have constStream (t : ℝ) : ∫ x, S.streamTrace t x ∂C.streamMeasure = S.radial.moment 0 1 1 t := by
    have H := C.stream_inner (A:=1) (B:=1) S.continuous t 0 (a:=1)
      (fun x _ => by simp [arc,unitPhase,stretch]) (fun x _ => by simp [arc,unitPhase,stretch])
    simp only [ContinuousMap.one_apply,mul_one] at H
    change (∫ x, (C.slice S.value S.continuous t x).re ∂C.streamMeasure) = _
    rw [H]
    unfold Solution.moment
    simp [projection_components,radial,conjugateArc,arc,unitPhase,stretch,S.continuous]
  rw [constStream,constStream,S.radial.moment_law (k:=0) 1 1 (by simp [arc,unitPhase,stretch,radial])
      (by simp [arc,unitPhase,stretch,radial]) t,zero_mul,Real.exp_zero,one_mul]

/-- After subtracting a reference-radius trace, the constant angular mode also
disappears. This gives a finite exact identity at each angular point. -/
theorem finite_difference (t : ℝ) (x : I) :
    S.streamTrace t x - S.streamTrace 0 x =
      ∑ i ∈ (C.finite_frequencies S.power).toFinset,
        ((Real.exp (C.frequency i*t)-1)*S.coefficient i) * C.streamFactor (C.transfer i) x := by
  classical
  let μ := C.streamMeasure
  let ν := C.conjugateMeasure
  let T := ContinuousMap.toLp (E:=ℝ) 2 μ ℝ
  let w := S.streamTrace t-S.streamTrace 0
  have hw : T w ∈ MeanZero μ := by
    rw [mem_meanZero]
    have h := integral_congr_ae (ContinuousMap.coeFn_toLp (p:=2) (μ:=μ) (𝕜:=ℝ) w)
    change ∫ x,(ContinuousMap.toLp 2 μ ℝ w) x ∂μ = 0
    rw [h]
    have hi (s : ℝ) : Integrable (S.streamTrace s) μ :=
      (S.streamTrace s).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change ∫ x,S.streamTrace t x - S.streamTrace 0 x ∂μ = 0
    rw [integral_sub (hi t) (hi 0),S.total_law,sub_self]
  let d : MeanZero μ := ⟨T w,hw⟩
  let e := angularBasis μ ν
  let c (i : C.Index) := (Real.exp (C.frequency i*t)-1)*S.coefficient i
  let s := (C.finite_frequencies S.power).toFinset
  have hrep (i : C.Index) : e.repr d i=c i := by
    rw [HilbertBasis.repr_apply_apply]
    change inner ℝ ((angularBasis μ ν i : MeanZero μ):Space μ) (T w) = _
    rw [angularBasis_apply]
    change inner ℝ (C.eigen i : Space μ) (T (S.streamTrace t-S.streamTrace 0))=_
    rw [map_sub,inner_sub_right]
    change inner ℝ (C.eigen i : Space μ) (S.field t) - S.coefficient i = _
    rw [S.coefficient_law];dsimp [c];ring
  have hfin : (∑ i ∈ s,c i • e i)=d := by
    rw [← (e.hasSum_repr d).tsum_eq,tsum_eq_sum (s:=s)]
    · simp [hrep]
    · intro i hi
      have hh : S.power < C.frequency i := by simpa [s] using hi
      rw [hrep];simp [c,S.coefficient_zero hh]
  let Z := ∑ i ∈ s,c i • C.streamFactor (C.transfer i)
  have heq : T Z=T w := by
    have hh := congrArg (fun z : MeanZero μ => (z:Space μ)) hfin
    simp only [Submodule.coe_sum,Submodule.coe_smul_of_tower,angularBasis_apply,e] at hh
    change ContinuousMap.toLp 2 C.streamMeasure ℝ (∑ i ∈ s,c i • C.streamFactor (C.transfer i)) = _
    simp only [map_sum,map_smul,C.streamFactor_toLp];exact hh
  have hae : (Z:I→ℝ) =ᵐ[μ] w := (ContinuousMap.coeFn_toLp (p:=2) (μ:=μ) (𝕜:=ℝ) Z).symm.trans <|
    (show (T Z:I→ℝ) =ᵐ[μ] T w from heq ▸ EventuallyEq.rfl).trans (ContinuousMap.coeFn_toLp (p:=2) (μ:=μ) (𝕜:=ℝ) w)
  have hp := congrFun (Measure.eq_of_ae_eq hae Z.continuous w.continuous) x
  simpa [Z,w,c,s,smul_eq_mul] using hp.symm

/-- Continuity at the vertex removes the residual reference value. -/
theorem finite_stream (t : ℝ) (x : I) :
    S.streamTrace t x = ∑ i ∈ (C.finite_frequencies S.power).toFinset,
      Real.exp (C.frequency i*t)*S.coefficient i * C.streamFactor (C.transfer i) x := by
  classical
  let s := (C.finite_frequencies S.power).toFinset
  have hu : Tendsto (fun t => S.streamTrace t x) atBot (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (S.at_vertex _)
  have he (i : C.Index) : Tendsto (fun t => Real.exp (C.frequency i*t)) atBot (𝓝 0) :=
    Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (C.frequency_pos i)).mpr tendsto_id)
  have hlim := tendsto_finsetSum s (fun i (_ : i∈s) =>
    (((he i).sub_const 1).mul_const (S.coefficient i)).mul_const (C.streamFactor (C.transfer i) x))
  have hz := tendsto_nhds_unique_of_eventuallyEq (hu.sub_const (S.streamTrace 0 x)) hlim
    (.of_forall fun t => S.finite_difference t x)
  have H := S.finite_difference t x
  have hd : ∑ i ∈ s, ((Real.exp (C.frequency i*t)-1)*S.coefficient i)*C.streamFactor (C.transfer i) x =
      (∑ i ∈ s, Real.exp (C.frequency i*t)*S.coefficient i*C.streamFactor (C.transfer i) x) -
      ∑ i ∈ s,S.coefficient i*C.streamFactor (C.transfer i) x := by
    rw [← Finset.sum_sub_distrib];apply Finset.sum_congr rfl;intro i hi;ring
  change _ = ∑ i ∈ s,_ at H ⊢
  simp only [zero_sub,zero_sub,neg_mul,one_mul,Finset.sum_neg_distrib,neg_inj] at hz
  linarith

end LogSolution
end Muskat.Two.AngularCone
