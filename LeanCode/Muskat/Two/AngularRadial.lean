module

public import Muskat.Two.AngularModes

@[expose] public section

/-! # Exact radial evolution of angular projections in logarithmic coordinates

Cauchy's theorem is applied on each closed log-polar rectangle. The horizontal
boundary integral contains only the physical stream and its continuous
conjugate. The two interface contributions therefore cancel.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory
open scoped Topology Interval

namespace Muskat.Two.AngularRadial

def logPoint (t θ : ℝ) : ℂ := (t:ℂ)+(θ:ℂ)*Complex.I

@[simp] theorem logPoint_re (t θ : ℝ) : (logPoint t θ).re = t := by simp [logPoint]
@[simp] theorem logPoint_im (t θ : ℝ) : (logPoint t θ).im = θ := by simp [logPoint]

def arc (m k : ℝ) (A : ℂ) (θ : ℝ) : ℂ := stretch m (A*unitPhase (k*θ))

def pair (m : ℝ) (w v : ℂ) : ℝ := m*w.re*v.re + w.im*v.im/m
def wronskian (w v : ℂ) : ℝ := w.im*v.re - w.re*v.im

def integrand (f : ℂ → ℂ) (m k : ℝ) (A : ℂ) (z : ℂ) : ℂ :=
  (m:ℂ)*(starRingEnd ℂ A)*Complex.exp (-(k:ℂ)*z)*stretch m⁻¹ (f z)

theorem integrand_continuous {f : ℂ → ℂ} (hf : Continuous f) (m k : ℝ) (A : ℂ) :
    Continuous (integrand f m k A) := by
  unfold integrand
  exact ((continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul continuous_id))).mul
    ((stretch_continuous _).comp hf))

theorem radial_factor (k t θ : ℝ) :
    Complex.exp (-(k:ℂ)*logPoint t θ) =
      (Real.exp (-k*t):ℂ) * starRingEnd ℂ (unitPhase (k*θ)) := by
  rw [Complex.ofReal_exp]
  change Complex.exp _ = _*starRingEnd ℂ (Complex.exp _)
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp [logPoint];ring

theorem integrand_at {f : ℂ → ℂ} {m : ℝ} (hm : m ≠ 0) (k t θ : ℝ) (A : ℂ) :
    (integrand f m k A (logPoint t θ)).re =
      Real.exp (-k*t)*pair m (f (logPoint t θ)) (arc m k A θ) ∧
    (integrand f m k A (logPoint t θ)).im =
      Real.exp (-k*t)*wronskian (f (logPoint t θ)) (arc m k A θ) := by
  rw [integrand,radial_factor]
  let V := A*unitPhase (k*θ)
  have he : (m:ℂ)*starRingEnd ℂ A*((Real.exp (-k*t):ℂ)*starRingEnd ℂ (unitPhase (k*θ))) =
      ((Real.exp (-k*t)*m:ℝ):ℂ)*starRingEnd ℂ V := by
    simp [V];ring
  rw [he]
  change _ = _ * pair m _ (stretch m V) ∧ _ = _ * wronskian _ (stretch m V)
  generalize Real.exp (-k*t) = R
  constructor <;> simp [stretch,pair,wronskian,Complex.mul_re,Complex.mul_im] <;> field_simp [hm] <;> ring

def horizontal (f : ℂ → ℂ) (k t₁ t₂ θ : ℝ) (v : ℂ) : ℝ :=
  ∫ t in t₁..t₂, Real.exp (-k*t)*wronskian (f (logPoint t θ)) v

def projection (f : ℂ → ℂ) (m k : ℝ) (A : ℂ) (a b t : ℝ) : ℝ :=
  ∫ θ in a..b, pair m (f (logPoint t θ)) (arc m k A θ)

/-- Projection on one finite log-polar rectangle. The differentiability
assumption applies only in its interior. -/
theorem rectangle_local {f : ℂ → ℂ} (hf : Continuous f) {m k a b : ℝ} (hm : m ≠ 0)
    (hab : a ≤ b) (A : ℂ) (t₁ t₂ : ℝ)
    (hD : DifferentiableOn ℂ (fun z => stretch m⁻¹ (f z))
      {z | z.re ∈ Ioo (min t₁ t₂) (max t₁ t₂) ∧ z.im ∈ Ioo a b}) :
    horizontal f k t₁ t₂ a (arc m k A a)-horizontal f k t₁ t₂ b (arc m k A b) +
      Real.exp (-k*t₂)*projection f m k A a b t₂ - Real.exp (-k*t₁)*projection f m k A a b t₁ = 0 := by
  let F := integrand f m k A
  have hc : Continuous F := integrand_continuous hf _ _ _
  have hd : DifferentiableOn ℂ F {z | z.re ∈ Ioo (min t₁ t₂) (max t₁ t₂) ∧ z.im ∈ Ioo a b} := by
    exact ((differentiableOn_const _).mul ((Complex.differentiable_exp.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn)).mul hD
  have hh := Complex.integral_boundary_rect_eq_zero_of_continuousOn_of_differentiableOn F
    (logPoint t₁ a) (logPoint t₂ b) hc.continuousOn (hd.mono (by
      intro z hz
      exact ⟨by simpa using hz.1,by simpa [min_eq_left hab,max_eq_right hab] using hz.2⟩))
  simp only [logPoint_re,logPoint_im,smul_eq_mul] at hh
  have S (t a b : ℝ) : (∫ θ in a..b, F (t+θ*Complex.I)).re = Real.exp (-k*t)*projection f m k A a b t := by
    have hi : IntervalIntegrable (fun θ : ℝ => F (t+θ*Complex.I)) volume a b :=
      (hc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).intervalIntegrable ..
    rw [show (∫ θ in a..b, F (t+θ*Complex.I)).re = ∫ θ in a..b,(F (t+θ*Complex.I)).re from (intervalIntegral.intervalIntegral_re hi).symm]
    rw [projection,← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun θ _ => (integrand_at hm k t θ A).1)
  have W (θ : ℝ) : (∫ t in t₁..t₂, F (t+θ*Complex.I)).im = horizontal f k t₁ t₂ θ (arc m k A θ) := by
    have hi : IntervalIntegrable (fun t : ℝ => F (t+θ*Complex.I)) volume t₁ t₂ :=
      (hc.comp (Complex.continuous_ofReal.add continuous_const)).intervalIntegrable ..
    rw [show (∫ t in t₁..t₂, F (t+θ*Complex.I)).im = ∫ t in t₁..t₂,(F (t+θ*Complex.I)).im from (intervalIntegral.intervalIntegral_im hi).symm]
    exact intervalIntegral.integral_congr (fun t _ => (integrand_at hm k t θ A).2)
  simpa only [Complex.sub_im,Complex.add_im,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_add,Complex.zero_im,W,S] using congrArg Complex.im hh

/-- Global-strip form of the sector projection identity. -/
theorem rectangle {f : ℂ → ℂ} (hf : Continuous f) {m k a b : ℝ} (hm : m ≠ 0)
    (hab : a ≤ b) (hD : DifferentiableOn ℂ (fun z => stretch m⁻¹ (f z)) {z | z.im ∈ Ioo a b})
    (A : ℂ) (t₁ t₂ : ℝ) :
    horizontal f k t₁ t₂ a (arc m k A a)-horizontal f k t₁ t₂ b (arc m k A b) +
      Real.exp (-k*t₂)*projection f m k A a b t₂ - Real.exp (-k*t₁)*projection f m k A a b t₁ = 0 :=
  rectangle_local hf hm hab A t₁ t₂ (hD.mono (fun _ hz => hz.2))

/-- Two-phase projection conservation. The physical value and mode agree at
one seam and periodically at the other. -/
theorem conserved {f : ℂ → ℂ} (hf : Continuous f) {m n k a b c : ℝ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hab : a ≤ b) (hbc : b ≤ c)
    (hD : DifferentiableOn ℂ (fun z => stretch m⁻¹ (f z)) {z | z.im ∈ Ioo a b})
    (hE : DifferentiableOn ℂ (fun z => stretch n⁻¹ (f z)) {z | z.im ∈ Ioo b c})
    (A B : ℂ) (hb : arc m k A b = arc n k B b) (hc : arc m k A a = arc n k B c)
    (per : ∀ t, f (logPoint t a)=f (logPoint t c)) (t₁ t₂ : ℝ) :
    Real.exp (-k*t₂)*(projection f m k A a b t₂ + projection f n k B b c t₂) =
      Real.exp (-k*t₁)*(projection f m k A a b t₁ + projection f n k B b c t₁) := by
  have H := rectangle hf hm hab hD A t₁ t₂ (k:=k)
  have G := rectangle hf hn hbc hE B t₁ t₂ (k:=k)
  have hper : horizontal f k t₁ t₂ a (arc m k A a) = horizontal f k t₁ t₂ c (arc n k B c) := by
    apply intervalIntegral.integral_congr; intro t ht;dsimp only;rw [hc,per]
  rw [hb,hper] at H
  linarith

end Muskat.Two.AngularRadial
