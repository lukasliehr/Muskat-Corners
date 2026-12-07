module

public import Muskat.Two.AngularRadialGrowth
public import Muskat.Two.AngularODE
public import Muskat.Two.AngularBasis

@[expose] public section

/-! # Scalar projections and their realization as weighted inner products -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology Interval

namespace Muskat.Two.AngularRadial

def streamArc (f : ℂ → ℂ) (m k : ℝ) (A : ℂ) (a b t : ℝ) : ℝ :=
  m * ∫ θ in a..b,(f (logPoint t θ)).re * (arc m k A θ).re

def conjugateArc (f : ℂ → ℂ) (m k : ℝ) (A : ℂ) (a b t : ℝ) : ℝ :=
  m⁻¹ * ∫ θ in a..b,(f (logPoint t θ)).im * (arc m k A θ).im

theorem projection_components {f : ℂ → ℂ} (hf : Continuous f) (m k : ℝ) (A : ℂ) (a b t : ℝ) :
    projection f m k A a b t = streamArc f m k A a b t + conjugateArc f m k A a b t := by
  have H := hf.comp (show Continuous (logPoint t) from continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
  have U := (Complex.continuous_re.comp H).mul (Complex.continuous_re.comp (arc_continuous m k A))
  have V := (Complex.continuous_im.comp H).mul (Complex.continuous_im.comp (arc_continuous m k A))
  have hi : IntervalIntegrable (fun θ => m*((f (logPoint t θ)).re*(arc m k A θ).re)) volume a b := (continuous_const.mul U).intervalIntegrable ..
  have hj : IntervalIntegrable (fun θ => m⁻¹*((f (logPoint t θ)).im*(arc m k A θ).im)) volume a b := (continuous_const.mul V).intervalIntegrable ..
  rw [streamArc,conjugateArc,← intervalIntegral.integral_const_mul,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hi hj]
  apply intervalIntegral.integral_congr; intro θ hθ;dsimp [pair];ring

theorem streamArc_reverse (f : ℂ → ℂ) (m k : ℝ) (A : ℂ) (a b t : ℝ) :
    streamArc f m (-k) (starRingEnd ℂ A) a b t = streamArc f m k A a b t := by
  simp [streamArc,arc_reverse]

theorem conjugateArc_reverse (f : ℂ → ℂ) (m k : ℝ) (A : ℂ) (a b t : ℝ) :
    conjugateArc f m (-k) (starRingEnd ℂ A) a b t = -conjugateArc f m k A a b t := by
  simp [conjugateArc,arc_reverse,intervalIntegral.integral_neg]

namespace Solution

variable (S : Solution)

def stream (k : ℝ) (A B : ℂ) (t : ℝ) : ℝ :=
  streamArc S.value S.left k A S.a S.b t + streamArc S.value S.right k B S.b S.c t

def conjugate (k : ℝ) (A B : ℂ) (t : ℝ) : ℝ :=
  conjugateArc S.value S.left k A S.a S.b t + conjugateArc S.value S.right k B S.b S.c t

theorem positive_moment {k : ℝ} (hk : 0 < k) {A B : ℂ}
    (hb : arc S.left k A S.b=arc S.right k B S.b)
    (hc : arc S.left k A S.a=arc S.right k B S.c) (t : ℝ) :
    S.moment k A B t = 2*S.stream k A B t ∧ S.conjugate k A B t = S.stream k A B t := by
  have neg := S.moment_vanish (starRingEnd ℂ A) (starRingEnd ℂ B)
    (by simpa only [arc_reverse] using congrArg (starRingEnd ℂ) hb)
    (by simpa only [arc_reverse] using congrArg (starRingEnd ℂ) hc)
    (Or.inl (neg_lt_zero.mpr hk)) t
  simp only [moment,projection_components S.continuous,streamArc_reverse,conjugateArc_reverse] at neg
  simp only [moment,projection_components S.continuous,stream,conjugate]
  constructor <;> linarith

theorem stream_law {k : ℝ} (hk : 0 < k) {A B : ℂ}
    (hb : arc S.left k A S.b=arc S.right k B S.b)
    (hc : arc S.left k A S.a=arc S.right k B S.c) (t : ℝ) :
    S.stream k A B t = Real.exp (k*t)*S.stream k A B 0 := by
  have H := S.moment_law A B hb hc t
  rw [(S.positive_moment hk hb hc t).1,(S.positive_moment hk hb hc 0).1] at H
  linarith

theorem high_stream_zero {k : ℝ} (hk : S.power < k) {A B : ℂ}
    (hb : arc S.left k A S.b=arc S.right k B S.b)
    (hc : arc S.left k A S.a=arc S.right k B S.c) (t : ℝ) : S.stream k A B t = 0 := by
  have H := S.moment_vanish A B hb hc (Or.inr hk) t
  linarith [(S.positive_moment (S.power_nonnegative.trans_lt hk) hb hc t).1]

end Solution
end Muskat.Two.AngularRadial

namespace Muskat.Two.AngularCone
open AngularRadial

variable (C : AngularCone)

/-- Physical log-polar trace on one normalized angular period. -/
def slice (f : ℂ → ℂ) (hf : Continuous f) (t : ℝ) : C(I,ℂ) :=
  ⟨fun x => f (logPoint t (C.theta x)),hf.comp (continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_const.mul continuous_subtype_val))).mul continuous_const))⟩

theorem weighted_integral (dual : Bool) (F : C(I,ℝ)) :
    ∫ x, F x ∂(C.weights dual).measure =
      ((C.weights dual).left:ℝ) * (∫ x in (0:ℝ)..(C.splitPoint:ℝ), ArcWeight.lift F x) +
      ((C.weights dual).right:ℝ) * ∫ x in (C.splitPoint:ℝ)..1,ArcWeight.lift F x := by
  let w := C.weights dual
  have hi {ρ : Measure I} [IsFiniteMeasure ρ] : Integrable F ρ :=
    F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [ArcWeight.measure,integral_add_measure hi hi,integral_smul_nnreal_measure,integral_smul_nnreal_measure]
  change w.left • (∫ x in Iic C.splitPoint,F x) + w.right • (∫ x in Ioi C.splitPoint,F x) = _
  have hL : Iic C.splitPoint =ᵐ[(volume:Measure I)] Ioc 0 C.splitPoint := by
    have H := Ioc_ae_eq_Icc (μ:=(volume:Measure I)) (a:=(0:I)) (b:=C.splitPoint)
    simpa [show Icc (0:I) C.splitPoint = Iic C.splitPoint by ext x; simp [unitInterval.nonneg'] ] using H.symm
  have hR : Ioi C.splitPoint = Ioc C.splitPoint 1 := by ext x;simp [unitInterval.le_one']
  rw [setIntegral_congr_set hL,hR,ArcWeight.integral_Ioc_volume F unitInterval.nonneg',ArcWeight.integral_Ioc_volume F unitInterval.le_one'];rfl

/-- Conversion between the weighted Hilbert product and the physical angular
stream projection. -/
theorem stream_inner {f : ℂ → ℂ} (hf : Continuous f) (t k : ℝ)
    {A B : ℂ} {a : C(I,ℝ)} (ha : ∀ x : I, x ≤ C.splitPoint → a x = (arc C.lower k A (C.theta x)).re)
    (hb : ∀ x : I, C.splitPoint ≤ x → a x = (arc C.upper k B (C.theta x)).re) :
    ∫ x, (C.slice f hf t x).re*a x ∂(C.weights false).measure =
      streamArc f C.lower k A (-C.lowerAngle) C.lowerAngle t +
        streamArc f C.upper k B C.lowerAngle (2*π-C.lowerAngle) t := by
  let F : C(I,ℝ) := ⟨_,(Complex.continuous_re.comp (C.slice f hf t).continuous).mul a.continuous⟩
  have H := C.weighted_integral false F
  rw [← C.theta_one,← C.theta_zero,← C.theta_split]
  change _ = _ + _
  rw [show (∫ x, (C.slice f hf t x).re*a x ∂(C.weights false).measure) = _ from H]
  have comb (x y : I) (hxy : x ≤ y) (m : ℝ) (P : ℂ)
      (hp : ∀ u : I, x ≤ u → u ≤ y → a u=(arc m k P (C.theta u)).re) :
      2*π*m*(∫ u in (x:ℝ)..y,ArcWeight.lift F u) = streamArc f m k P (C.theta x) (C.theta y) t := by
    let V (θ : ℝ) := (f (logPoint t θ)).re*(arc m k P θ).re
    have hh : ∫ s in (x:ℝ)..y,ArcWeight.lift F s = ∫ s in (x:ℝ)..y,V (C.theta s) := by
      apply intervalIntegral.integral_congr
      intro s hs
      rw [uIcc_of_le (show (x:ℝ) ≤ y from hxy)] at hs
      let u : I := ⟨s,x.2.1.trans hs.1,hs.2.trans y.2.2⟩
      change ArcWeight.lift F (u:ℝ) = _
      rw [ArcWeight.lift_coe]
      change _*a u = _
      rw [hp u hs.1 hs.2];rfl
    have hz := intervalIntegral.smul_integral_comp_add_mul (a:=(x:ℝ)) (b:=(y:ℝ)) V (2*π) (-C.lowerAngle)
    change 2*π*(∫ s in (x:ℝ)..y,V (C.theta s)) = ∫ s in C.theta x..C.theta y,V s at hz
    rw [hh]; change _ = m*∫ s in C.theta x..C.theta y,V s
    rw [← hz];ring
  exact congrArg₂ (·+·) (comb 0 C.splitPoint unitInterval.nonneg' _ _ (fun u _ => ha u))
    (comb C.splitPoint 1 unitInterval.le_one' _ _ (fun u h _ => hb u h))

end Muskat.Two.AngularCone
