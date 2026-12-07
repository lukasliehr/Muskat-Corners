module

public import Muskat.Two.AngularCoordinate
public import Muskat.Two.Wedge
public import Muskat.Two.ConformalPhase

@[expose] public section

/-! # The angular cone associated with a downward graph wedge -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two

@[simp] theorem unitPhase_re (θ : ℝ) : (unitPhase θ).re=Real.cos θ := by
  simp [unitPhase,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]
@[simp] theorem unitPhase_im (θ : ℝ) : (unitPhase θ).im=Real.sin θ := by
  simp [unitPhase,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]

def graphCone {p q l h : ℝ} (hpq : q < p) (hl : 0 < l) (hh : 0 < h) : AngularCone where
  lowerAngle := opening p q/2
  lower := l
  upper := h
  angle_pos := by unfold opening;linarith [Real.neg_pi_div_two_lt_arctan q,Real.arctan_lt_pi_div_two p]
  angle_lt := by unfold opening;linarith [Real.arctan_strictMono hpq]
  lower_pos := hl
  upper_pos := hh

theorem wedge_eq_min {p q : ℝ} (hpq : q ≤ p) (x : ℝ) : wedge p q x = min (p*x) (q*x) := by
  by_cases hx : x<0
  · rw [wedge,if_pos hx,min_eq_left (mul_le_mul_of_nonpos_right hpq hx.le)]
  · rw [wedge,if_neg hx,min_eq_right (mul_le_mul_of_nonneg_right hpq (le_of_not_gt hx))]

theorem rotate_polar (β r θ : ℝ) :
    unitPhase β*(r • unitPhase θ) = r • unitPhase (β+θ) := by rw [unitPhase_add,mul_smul_comm]

theorem rotate_log (β : ℝ) (z : ℂ) :
    unitPhase β*Complex.exp z = Real.exp z.re • unitPhase (β+z.im) := by
  have he : AngularRadial.logPoint z.re z.im=z := by apply Complex.ext <;> simp
  rw [← he,AngularCone.exp_logPoint,rotate_polar,AngularRadial.logPoint_re,AngularRadial.logPoint_im]

theorem graph_axis_right (p q : ℝ) : bisector p q+opening p q/2=Real.arctan q := by unfold bisector;ring

theorem graph_axis_left (p q : ℝ) : bisector p q-opening p q/2=Real.arctan p-π := by unfold bisector opening;ring

theorem sin_compare (s m : ℝ) :
    Real.sin (s-Real.arctan m)=(Real.sin s-m*Real.cos s)*Real.cos (Real.arctan m) := by
  have hc := Real.cos_arctan_pos m
  have h := Real.tan_arctan m
  rw [Real.tan_eq_sin_div_cos,div_eq_iff hc.ne'] at h
  rw [Real.sin_sub,h];ring

/-- Rotation by the bisector carries the lower open sector strictly below
the wedge, and the complementary open sector strictly above it. -/
theorem graph_sector_geometry {p q l h : ℝ} (hpq : q < p) (hl : 0 < l) (hh : 0 < h) :
    let C := graphCone hpq hl hh
    (∀ z ∈ AngularCone.sector (-C.lowerAngle) C.lowerAngle,unitPhase (bisector p q)*z ∈ below (wedge p q)) ∧
    (∀ z ∈ AngularCone.sector C.lowerAngle (2*π-C.lowerAngle),wedge p q (unitPhase (bisector p q)*z).re <
      (unitPhase (bisector p q)*z).im) := by
  let α := opening p q/2
  let β := bisector p q
  have left : β-α=Real.arctan p-π := graph_axis_left ..
  have right : β+α=Real.arctan q := graph_axis_right ..
  have hp := Real.arctan_strictMono hpq
  have ltr := Real.arctan_lt_pi_div_two p
  have gtr := Real.neg_pi_div_two_lt_arctan q
  have klow {s m : ℝ} (h : s-Real.arctan m ∈ Ioo (-π) 0) : Real.sin s < m*Real.cos s := by
    have H := Real.sin_neg_of_neg_of_neg_pi_lt h.2 h.1
    rw [sin_compare] at H
    exact sub_neg.mp (neg_of_mul_neg_left H (Real.cos_arctan_pos _).le)
  have kup {s m : ℝ} (h : s-Real.arctan m ∈ Ioo 0 π) : m*Real.cos s < Real.sin s := by
    have H := Real.sin_pos_of_pos_of_lt_pi h.1 h.2
    rw [sin_compare] at H
    exact sub_pos.mp (pos_of_mul_pos_left H (Real.cos_arctan_pos _).le)
  constructor
  · rintro _ ⟨z,hz,rfl⟩
    change -α < z.im ∧ z.im < α at hz
    change (unitPhase β*Complex.exp z).im < wedge p q (unitPhase β*Complex.exp z).re
    rw [rotate_log,wedge_eq_min hpq.le,lt_min_iff]
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,unitPhase_re,unitPhase_im]
    constructor
    · nlinarith only [mul_lt_mul_of_pos_left (klow (m:=p) (s:=β+z.im) ⟨by linarith,by linarith⟩) (Real.exp_pos z.re)]
    · nlinarith only [mul_lt_mul_of_pos_left (klow (m:=q) (s:=β+z.im) ⟨by linarith,by linarith⟩) (Real.exp_pos z.re)]
  · rintro _ ⟨z,hz,rfl⟩
    change α < z.im ∧ z.im < 2*π-α at hz
    change wedge p q (unitPhase β*Complex.exp z).re < (unitPhase β*Complex.exp z).im
    rw [rotate_log,wedge_eq_min hpq.le,min_lt_iff]
    simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,unitPhase_re,unitPhase_im]
    by_cases h : β+z.im ≤ Real.arctan p
    · apply Or.inr
      nlinarith only [mul_lt_mul_of_pos_left (kup (m:=q) (s:=β+z.im) ⟨by linarith,by linarith⟩) (Real.exp_pos z.re)]
    · apply Or.inl
      nlinarith only [mul_lt_mul_of_pos_left (kup (m:=p) (s:=β+z.im) ⟨by linarith,by linarith⟩) (Real.exp_pos z.re)]

/-- The hydraulic weak conjugate equations on the original wedge give precisely
the two holomorphic functions required by the rotated-sector classification. -/
theorem graph_sector_analytic {p q l h : ℝ} (hpq : q < p) (hl : 0 < l) (hh : 0 < h)
    {u v : ℂ → ℝ} {D : ℂ → ℂ} (cu : Continuous u) (cv : Continuous v)
    (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v (conjugateGradient (phaseValue (wedge p q) l h) D)) :
    let C := graphCone hpq hl hh
    let F (z : ℂ) := (⟨u (unitPhase (bisector p q)*z),v (unitPhase (bisector p q)*z)⟩ : ℂ)
    AnalyticOnNhd ℂ (fun z => stretch l⁻¹ (F z)) (AngularCone.sector (-C.lowerAngle) C.lowerAngle) ∧
    AnalyticOnNhd ℂ (fun z => stretch h⁻¹ (F z)) (AngularCone.sector C.lowerAngle (2*π-C.lowerAngle)) := by
  have rot : AnalyticOnNhd ℂ (fun z : ℂ => unitPhase (bisector p q)*z) univ := analyticOnNhd_const.mul analyticOnNhd_id
  have low := analytic_constant_phase cu cv hu hv (isOpen_below (wedge_continuous p q)) hl.ne'
    (fun z hz => if_pos hz)
  let U := {z : ℂ | wedge p q z.re < z.im}
  have up : IsOpen U := isOpen_lt ((wedge_continuous p q).comp Complex.continuous_re) Complex.continuous_im
  have high := analytic_constant_phase cu cv hu hv up hh.ne' (fun z hz => if_neg (not_lt.mpr hz.le))
  have geo := graph_sector_geometry hpq hl hh
  constructor
  · intro z hz
    simpa [Function.comp_def,stretch,div_eq_mul_inv,mul_comm l⁻¹] using (low _ (geo.1 _ hz)).comp (rot z trivial)
  · intro z hz
    simpa [Function.comp_def,stretch,div_eq_mul_inv,mul_comm h⁻¹] using (high _ (geo.2 _ hz)).comp (rot z trivial)

/-- The graph sample at one horizontal unit is on the right cone interface. -/
theorem rightSlopePoint (p q : ℝ) :
    (⟨1,q⟩ : ℂ) = unitPhase (bisector p q)*((Real.cos (Real.arctan q))⁻¹ • unitPhase (opening p q/2)) := by
  rw [rotate_polar,graph_axis_right]
  apply Complex.ext
  · simp only [Complex.smul_re,smul_eq_mul,unitPhase_re,inv_mul_cancel₀ (Real.cos_arctan_pos q).ne']
  · have H := Real.tan_arctan q
    rw [Real.tan_eq_sin_div_cos] at H
    simpa only [Complex.smul_im,smul_eq_mul,unitPhase_im,div_eq_inv_mul] using H.symm

end Muskat.Two
