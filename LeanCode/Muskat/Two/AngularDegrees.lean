module

public import Muskat.Two.AngularPhase

@[expose] public section

/-! # The degrees and parity of periodic two-phase angular modes -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric
open scoped Topology

namespace Muskat.Two

/-- The half opening of the lower sector and the conductivities of the two arcs. -/
structure AngularCone where
  lowerAngle : ℝ
  lower : ℝ
  upper : ℝ
  angle_pos : 0 < lowerAngle
  angle_lt : lowerAngle < π/2
  lower_pos : 0 < lower
  upper_pos : 0 < upper

namespace AngularCone

variable (C : AngularCone)

/-- The odd stream starts on the positive conjugate axis and the even stream
on the positive stream axis. -/
def parityAxis (odd : Bool) : ℝ := if odd then π/2 else 0

def halfPhase (odd : Bool) (k : ℝ) : ℝ :=
  ellipsePhase (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle) - parityAxis odd + k*(π-C.lowerAngle)

theorem halfPhase_continuous (odd : Bool) : Continuous (C.halfPhase odd) :=
  (((ellipsePhase_continuous (div_pos C.lower_pos C.upper_pos)).comp
    (continuous_const.add (continuous_id.mul continuous_const))).sub continuous_const).add (continuous_id.mul continuous_const)

theorem halfPhase_strictMono (odd : Bool) : StrictMono (C.halfPhase odd) := by
  intro a b hab
  have h := ellipsePhase_strictMono (div_pos C.lower_pos C.upper_pos)
    (add_lt_add_right (mul_lt_mul_of_pos_right hab C.angle_pos) (parityAxis odd))
  have hU : 0 < π-C.lowerAngle := by linarith [C.angle_lt,pi_pos]
  unfold halfPhase; linarith [mul_lt_mul_of_pos_right hab hU]

@[simp] theorem halfPhase_zero (odd : Bool) : C.halfPhase odd 0 = 0 := by cases odd <;> simp [halfPhase,parityAxis]

theorem halfPhase_error (odd : Bool) (k : ℝ) : |C.halfPhase odd k - k*π| < π/2 := by
  have h := ellipsePhase_error (C.lower/C.upper) (parityAxis odd+k*C.lowerAngle)
  convert h using 2
  dsimp [halfPhase];ring

/-- Every positive integer gives one and only one degree in each parity class.
The open half-integer bounds separate the first pair from all higher degrees. -/
theorem exists_unique_degree (odd : Bool) (j : ℕ) (hj : 0 < j) :
    ∃! k : ℝ, C.halfPhase odd k = j*π := by
  let a := (j:ℝ)-1/2
  let b := (j:ℝ)+1/2
  have hab : a < b := by dsimp [a,b]; linarith
  have ha := (abs_lt.mp (C.halfPhase_error odd a)).2
  have hb := (abs_lt.mp (C.halfPhase_error odd b)).1
  have H := intermediate_value_Icc hab.le (C.halfPhase_continuous odd).continuousOn
    (show (j:ℝ)*π ∈ Icc (C.halfPhase odd a) (C.halfPhase odd b) from ⟨by dsimp [a] at ha; linarith, by dsimp [b] at hb; linarith⟩)
  obtain ⟨k,hk,h⟩ := H
  exact ⟨k,h,fun x hx => (C.halfPhase_strictMono odd).injective (hx.trans h.symm)⟩

/-- Degree with a given positive half-turn index and parity. -/
def degree (odd : Bool) (j : ℕ+) := (C.exists_unique_degree odd j j.pos).exists.choose

theorem degree_spec (odd : Bool) (j : ℕ+) : C.halfPhase odd (C.degree odd j) = (j:ℝ)*π :=
  (C.exists_unique_degree odd j j.pos).exists.choose_spec

theorem degree_bounds (odd : Bool) (j : ℕ+) : (j:ℝ)-1/2 < C.degree odd j ∧ C.degree odd j < (j:ℝ)+1/2 := by
  have H := abs_lt.mp (C.halfPhase_error odd (C.degree odd j))
  rw [C.degree_spec] at H
  constructor
  · apply (mul_lt_mul_iff_left₀ pi_pos).mp
    nlinarith only [H.2]
  · apply (mul_lt_mul_iff_left₀ pi_pos).mp
    nlinarith only [H.1]

theorem degree_pos (odd : Bool) (j : ℕ+) : 0 < C.degree odd j := by
  have h : (1:ℝ) ≤ j := by exact_mod_cast j.pos
  linarith [(C.degree_bounds odd j).1]

theorem first_separated (odd odd' : Bool) {j : ℕ+} (hj : 1 < j) : C.degree odd 1 < C.degree odd' j := by
  have H := C.degree_bounds odd (1:ℕ+)
  have h : (2:ℝ) ≤ j := by exact_mod_cast (show 2 ≤ (j:ℕ) from hj)
  norm_num at H
  linarith [(C.degree_bounds odd' j).1]

/-- The sign of the correction at degree one interlaces the first even and odd
stream degrees about one. -/
theorem first_interlacing :
    (C.upper < C.lower → C.degree false 1 < 1 ∧ 1 < C.degree true 1) ∧
    (C.lower < C.upper → C.degree true 1 < 1 ∧ 1 < C.degree false 1) := by
  let m := C.lower/C.upper
  have hm : 0 < m := div_pos C.lower_pos C.upper_pos
  have hsin := Real.sin_pos_of_pos_of_lt_pi C.angle_pos (by linarith [C.angle_lt,pi_pos])
  have hcos := Real.cos_pos_of_mem_Ioo ⟨by linarith [C.angle_pos,pi_pos],C.angle_lt⟩
  have he (odd : Bool) : C.halfPhase odd 1 - π = arctan
      (((m-1)*sin (parityAxis odd+C.lowerAngle)*cos (parityAxis odd+C.lowerAngle))/
        (cos (parityAxis odd+C.lowerAngle)^2+m*sin (parityAxis odd+C.lowerAngle)^2)) := by
    change ellipsePhase m _ - _ + _ -π = _
    simp [ellipsePhase_def,parityAxis]
    ring
  have den (x : ℝ) : 0 < cos x ^ 2 + m*sin x^2 := by
    rcases eq_or_ne (sin x) 0 with h|h
    · have H := Real.sin_sq_add_cos_sq x; rw [h] at H; nlinarith
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hm (sq_pos_of_ne_zero h))
  have hshow (odd : Bool) :
      (π < C.halfPhase odd 1 → C.degree odd 1 < 1) ∧
        (C.halfPhase odd 1 < π → 1 < C.degree odd 1) := by
    have H := C.degree_spec odd (1:ℕ+)
    norm_num at H
    exact ⟨fun h => (C.halfPhase_strictMono odd).lt_iff_lt.mp (H.trans_lt h),
      fun h => (C.halfPhase_strictMono odd).lt_iff_lt.mp (h.trans_eq H.symm)⟩
  have ef := he false; have et := he true
  simp only [parityAxis,Bool.false_eq_true,if_false,zero_add] at ef
  simp only [parityAxis,if_true,Real.sin_add,Real.cos_add,Real.sin_pi_div_two,Real.cos_pi_div_two,one_mul,zero_mul,add_zero,zero_add,zero_sub] at et
  constructor
  · intro hup
    have hpos : 0 < m-1 := sub_pos.mpr ((one_lt_div C.upper_pos).mpr hup)
    apply And.intro ((hshow false).1 _) ((hshow true).2 _)
    · have H := arctan_pos.mpr (div_pos (mul_pos (mul_pos hpos hsin) hcos) (den C.lowerAngle)); linarith
    · have D : 0 < (-sin C.lowerAngle)^2 + m*cos C.lowerAngle^2 := by positivity
      have H := arctan_lt_zero.mpr (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos hpos hcos) (neg_neg_of_pos hsin)) D); linarith
  · intro hlo
    have hneg : m-1 < 0 := sub_neg.mpr ((div_lt_one C.upper_pos).mpr hlo)
    apply And.intro ((hshow true).1 _) ((hshow false).2 _)
    · have D : 0 < (-sin C.lowerAngle)^2 + m*cos C.lowerAngle^2 := by positivity
      have H := arctan_pos.mpr (div_pos (mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos hneg hcos) (neg_neg_of_pos hsin)) D); linarith
    · have H := arctan_lt_zero.mpr (div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg hsin) hcos) (den C.lowerAngle)); linarith

/-- The stream on the lower ray is nonzero for both first degrees. -/
theorem first_stream_ray_ne (odd : Bool) :
    Real.cos (parityAxis odd + C.degree odd 1*C.lowerAngle) ≠ 0 := by
  let k := C.degree odd 1
  have hk : 0 < k := C.degree_pos odd 1
  have hα : 0 < k*C.lowerAngle := mul_pos hk C.angle_pos
  have hbd : k < 3/2 := by
    have H := (C.degree_bounds odd 1).2
    norm_num at H; dsimp [k]; linarith
  cases odd with
  | false =>
    have H := C.degree_spec false 1
    change ellipsePhase _ (0+k*C.lowerAngle) - 0 + k*(π-C.lowerAngle) = _ at H
    norm_num at H
    have hlt : k*C.lowerAngle < π/2 := by
      by_contra! h
      have hh := (ellipsePhase_strictMono (div_pos C.lower_pos C.upper_pos)).monotone h
      rw [ellipsePhase_pi_div_two] at hh
      have ht := mul_lt_mul_of_pos_left (show C.lowerAngle < π-C.lowerAngle by linarith [C.angle_lt]) hk
      linarith
    change cos (0+k*C.lowerAngle) ≠ 0
    rw [zero_add]
    exact (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hlt⟩).ne'
  | true =>
    have hlt : k*C.lowerAngle < π := by
      nlinarith only [mul_lt_mul_of_pos_right hbd C.angle_pos,C.angle_lt,pi_pos]
    change cos (π/2+k*C.lowerAngle) ≠ 0
    simp [Real.cos_add,(sin_pos_of_pos_of_lt_pi hα hlt).ne']

end AngularCone
end Muskat.Two
