module

public import Muskat.One.Homogeneous

@[expose] public section

/-! # Gradient matching for a homogeneous released cone -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The complex parameter `1/(1+im)` of a line of real slope `m`. -/
def slopeParameter (m : ℝ) : ℂ := (1 + (m : ℂ)*Complex.I)⁻¹

theorem line_ne_zero (m : ℝ) : (1+(m : ℂ)*Complex.I) ≠ 0 := by
  intro h; have H := congrArg Complex.re h; norm_num [Complex.mul_re] at H

/-- Two distinct original slopes and matching translated parameters force the
exchanged negative reciprocal slopes. This is the algebra of two chords of the
circle centered at `1/2` and having the same directed length. -/
theorem matched_slope_chords {s t l r : ℝ} (hst : s ≠ t) (hsl : s ≠ l)
    (H : slopeParameter s - slopeParameter l = slopeParameter t - slopeParameter r) :
    l*t = -1 ∧ r*s = -1 := by
  have H' : slopeParameter s - slopeParameter t = slopeParameter l - slopeParameter r := by linear_combination H
  have chord {a b c d : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
      (h : a⁻¹ - b⁻¹ = c⁻¹ - d⁻¹) : (b-a)*c*d = (d-c)*a*b := by
    field_simp at h
    linear_combination h
  have he := chord (line_ne_zero s) (line_ne_zero t) (line_ne_zero l) (line_ne_zero r) H'
  have hre := congrArg Complex.re he
  have him := congrArg Complex.im he
  simp [Complex.mul_re,Complex.mul_im] at hre him
  have p : t*l = s*r := by linarith
  have q : (t-s)*(1-l*r) = (r-l)*(1-s*t) := by linarith
  have hpoly : (t-s)*(s-l)*(1+l*t) = 0 := by
    linear_combination s*q + (-1+s*t-l*t+s*l)*p
  have h := (mul_eq_zero.mp hpoly).resolve_left (mul_ne_zero (sub_ne_zero.mpr hst.symm) (sub_ne_zero.mpr hsl))
  exact ⟨by linarith, by linarith⟩

/-- An exactly homogeneous nonzero profile has an exactly homogeneous current graph. -/
theorem homogeneous_current_tangent {L : ℝ≥0} (P : GraphObstacle L) (hu : P.u ≠ 0)
    (hH : HomogeneousQuadratic P.u) (h0 : P.current 0 = 0) :
    P.current = tangentGraph (-P.current (-1)) (P.current 1) := by
  have hp := P.positiveSet_of_ne_zero hu
  have H (r : ℝ) (hr : 0 < r) (z : ℂ) : z.im < P.current z.re ↔ r*z.im < P.current (r*z.re) := by
    have H₁ := Set.ext_iff.mp hp z
    have H₂ := Set.ext_iff.mp hp (r • z)
    change (0 < P.u z ↔ z.im < P.current z.re) at H₁
    change (0 < P.u (r • z) ↔ (r • z).im < P.current (r • z).re) at H₂
    rw [hH r hr,Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul] at H₂
    exact H₁.symm.trans ((mul_pos_iff_of_pos_left (sq_pos_of_pos hr)).symm.trans H₂)
  have hom (r x : ℝ) (hr : 0 < r) : P.current (r*x) = r*P.current x := by
    apply le_antisymm
    · exact le_of_not_gt fun h => (lt_irrefl _) ((H r hr (apex P.current x)).mpr h)
    · by_contra! h
      let z : ℂ := ⟨x,P.current (r*x)/r⟩
      have hz : z.im < P.current z.re := (div_lt_iff₀ hr).mpr (by linarith)
      have hh := (H r hr z).mp hz
      change r*(P.current (r*x)/r) < P.current (r*x) at hh
      rw [mul_div_cancel₀ _ hr.ne'] at hh
      exact hh.false
  funext x
  rcases lt_trichotomy x 0 with h | rfl | h
  · have hh := hom (-x) (-1) (neg_pos.mpr h)
    simpa [tangentGraph,h.le,mul_comm] using hh
  · simp [tangentGraph,h0]
  · simpa [tangentGraph,h.not_ge,mul_comm] using hom x 1 h

end Muskat.Proof
