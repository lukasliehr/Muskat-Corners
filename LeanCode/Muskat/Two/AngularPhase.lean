module

public import Mathlib

@[expose] public section

/-! # Phase of a diagonal elliptic rotation

The angular map of `(cos θ,m sin θ)` is written as `θ` plus a correction in
`(-π/2,π/2)`. This gives a continuous lift on the full real line and keeps
track of turns across the coordinate axes.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric
open scoped Topology

namespace Muskat.Two

/-- The diagonal distortion of the usual circle. -/
def ellipsePoint (m x : ℝ) : ℂ := ⟨cos x,m*sin x⟩

def denominator (m x : ℝ) : ℝ := cos x^2+m*sin x^2
def numerator (m x : ℝ) : ℝ := (m-1)*sin x*cos x

def ellipsePhase (m x : ℝ) : ℝ := x+arctan (numerator m x/denominator m x)

theorem ellipsePhase_def (m x : ℝ) : ellipsePhase m x = x+arctan (((m-1)*sin x*cos x)/(cos x^2+m*sin x^2)) := rfl

theorem denominator_pos {m : ℝ} (hm : 0 < m) (x : ℝ) : 0 < denominator m x := by
  rcases eq_or_ne (sin x) 0 with h|h
  · have H := sin_sq_add_cos_sq x; simp only [h,zero_pow (by decide : 2 ≠ 0),zero_add] at H
    simp [denominator,h,H]
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hm (sq_pos_of_ne_zero h))

theorem ellipse_size_pos {m : ℝ} (hm : 0 < m) (x : ℝ) : 0 < cos x^2+m^2*sin x^2 := by
  simpa [denominator] using denominator_pos (sq_pos_of_pos hm) x

theorem ellipsePhase_continuous {m : ℝ} (hm : 0 < m) : Continuous (ellipsePhase m) := by
  unfold ellipsePhase
  have hd : Continuous (denominator m) := by unfold denominator; fun_prop
  have hn : Continuous (numerator m) := by unfold numerator; fun_prop
  exact continuous_id.add (continuous_arctan.comp (hn.div hd (fun x => (denominator_pos hm x).ne')))

theorem ellipsePhase_deriv {m : ℝ} (hm : 0 < m) (x : ℝ) :
    HasDerivAt (ellipsePhase m) (m/(cos x^2+m^2*sin x^2)) x := by
  have D := denominator_pos hm x
  have N := ellipse_size_pos hm x
  have hD : HasDerivAt (denominator m) (2*(m-1)*sin x*cos x) x := by
    apply (((hasDerivAt_cos x).pow 2).add (((hasDerivAt_sin x).pow 2).const_mul m)).congr_deriv
    simp; ring
  have hN : HasDerivAt (numerator m) ((m-1)*(cos x^2-sin x^2)) x := by
    apply ((((hasDerivAt_sin x).const_mul (m-1)).mul (hasDerivAt_cos x))).congr_deriv
    ring
  have H := (hasDerivAt_id x).add ((hasDerivAt_arctan _).comp x (hN.fun_div hD D.ne'))
  apply H.congr_deriv
  have trig := sin_sq_add_cos_sq x
  have den : (denominator m x)^2+(numerator m x)^2 = cos x^2+m^2*sin x^2 := by
    dsimp [denominator,numerator]
    linear_combination (cos x^2+m^2*sin x^2)*trig
  have sm : 0 < 1+(numerator m x/denominator m x)^2 := by positivity
  field_simp [D.ne',N.ne',sm.ne']
  dsimp [denominator,numerator] at *
  nlinarith only [trig,den,congrArg (fun z : ℝ => m*z) den,
    congrArg (fun z : ℝ => (cos x^2+m^2*sin x^2)*(cos x^2+m*sin x^2)*z) trig]

theorem ellipsePhase_strictMono {m : ℝ} (hm : 0 < m) : StrictMono (ellipsePhase m) :=
  strictMono_of_deriv_pos (fun x => (ellipsePhase_deriv hm x).deriv ▸ div_pos hm (ellipse_size_pos hm x))

theorem ellipsePhase_error (m x : ℝ) : |ellipsePhase m x-x| < π/2 := by
  change |x+arctan _-x| < _
  rw [add_sub_cancel_left,abs_lt]
  exact ⟨neg_pi_div_two_lt_arctan _,arctan_lt_pi_div_two _⟩

@[simp] theorem ellipsePhase_zero (m : ℝ) : ellipsePhase m 0 = 0 := by simp [ellipsePhase,numerator,denominator]
@[simp] theorem ellipsePhase_pi_div_two (m : ℝ) : ellipsePhase m (π/2) = π/2 := by simp [ellipsePhase,numerator,denominator]

theorem ellipsePhase_add_pi (m x : ℝ) : ellipsePhase m (x+π) = ellipsePhase m x+π := by
  simp [ellipsePhase,numerator,denominator]; ring

theorem ellipsePhase_neg (m x : ℝ) : ellipsePhase m (-x) = -ellipsePhase m x := by
  have H : numerator m (-x) = -numerator m x := by simp [numerator]
  have D : denominator m (-x) = denominator m x := by simp [denominator]
  simp only [ellipsePhase,H,D,neg_div,arctan_neg]; ring

/-- Unit complex value of the lifted phase. -/
theorem ellipsePhase_normalizes {m : ℝ} (hm : 0 < m) (x : ℝ) :
    Complex.exp ((ellipsePhase m x : ℂ)*Complex.I) = ellipsePoint m x/(‖ellipsePoint m x‖ : ℂ) := by
  let w := ellipsePoint m x
  let E := Complex.exp ((x : ℂ)*Complex.I)
  let q := w * (starRingEnd ℂ) E
  have hp : q.re = denominator m x := by
    simp [q,w,E,ellipsePoint,denominator,Complex.mul_re,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]; ring
  have hi : q.im = numerator m x := by
    simp [q,w,E,ellipsePoint,numerator,Complex.mul_im,Complex.exp_mul_I,← Complex.ofReal_sin,← Complex.ofReal_cos]; ring
  have hq : 0 < q.re := hp ▸ denominator_pos hm x
  have ha : q.arg = arctan (q.im/q.re) := by
    rw [← Complex.tan_arg,arctan_tan]
    · exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hq)
    · exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hq)
  have he : ellipsePhase m x = x+q.arg := by rw [ha,hp,hi]; rfl
  have E1 : ‖E‖ = 1 := by simp [E]
  have qnorm : ‖q‖ = ‖w‖ := by simp [q,E1]
  have wne : w ≠ 0 := fun h => hq.ne' (by simp [q,h])
  rw [he,Complex.ofReal_add,add_mul,Complex.exp_add]
  change E * _ = w/(‖w‖:ℂ)
  have hh := Complex.norm_mul_exp_arg_mul_I q
  rw [qnorm] at hh
  apply (eq_div_iff (by exact_mod_cast norm_ne_zero_iff.mpr wne : (‖w‖:ℂ) ≠ 0)).mpr
  have hE := Complex.mul_conj E
  rw [Complex.normSq_eq_norm_sq,E1] at hE
  simp only [one_pow,Complex.ofReal_one] at hE
  calc
    _ = E*q := by linear_combination E*hh
    _ = w := by dsimp [q]; linear_combination w*hE

end Muskat.Two
