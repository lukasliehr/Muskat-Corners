module

public import Muskat.One.ChartPhase

@[expose] public section

/-! Uniform angular control for the images of entire parameter rays. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem lowerAngle_smul {t : ℝ} (ht : 0 < t) (z : ℂ) : lowerAngle (t • z) = lowerAngle z := by
  rw [lowerAngle,lowerAngle,Complex.real_smul,← mul_assoc,mul_comm Complex.I (t : ℂ),mul_assoc,
    Complex.arg_real_mul _ ht]

/-- Rotate a derivative into a narrow cone about the positive real axis. -/
theorem derivative_rotation_cone {d : ℂ} {θ δ : ℝ} (hd : d ≠ 0) (hδ : 0 < δ)
    (h : |d.arg-θ| ≤ min (π/3) (δ/2)) :
    let a := Complex.exp (-(θ : ℂ)*Complex.I)*d
    0 < a.re ∧ |a.im| ≤ δ*a.re := by
  let a := d.arg-θ
  have he : Complex.exp (-(θ : ℂ)*Complex.I)*d = (‖d‖ : ℂ)*Complex.exp ((a : ℂ)*Complex.I) := by
    calc
      _ = Complex.exp (-(θ : ℂ)*Complex.I)*((‖d‖ : ℂ)*Complex.exp ((d.arg : ℂ)*Complex.I)) :=
        congrArg _ (Complex.norm_mul_exp_arg_mul_I d).symm
      _ = ‖d‖ * (Complex.exp (-(θ : ℂ)*Complex.I)*Complex.exp ((d.arg : ℂ)*Complex.I)) := by ring
      _ = _ := by rw [← Complex.exp_add]; congr 2; dsimp [a]; push_cast; ring
  have hcos := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg a) (show π/3 ≤ π by linarith [Real.pi_pos])
    (h.trans (min_le_left _ _))
  rw [Real.cos_abs,Real.cos_pi_div_three] at hcos
  have hsin := Real.abs_sin_le_abs (x := a) |>.trans (h.trans (min_le_right _ _))
  have hdpos := norm_pos_iff.mpr hd
  dsimp only
  rw [he]
  simp only [Complex.mul_re, Complex.mul_im,Complex.exp_re,Complex.exp_im,Complex.mul_I_re,
    Complex.mul_I_im,Complex.ofReal_im,Complex.ofReal_re, neg_zero, Real.exp_zero,one_mul,mul_zero,zero_mul,sub_zero,add_zero,zero_add,Complex.I_re,Complex.I_im,mul_one,
    abs_mul,abs_of_nonneg (norm_nonneg d)]
  constructor
  · exact mul_pos hdpos (by linarith)
  · nlinarith [mul_le_mul_of_nonneg_left hcos (mul_nonneg hδ.le hdpos.le),
      mul_le_mul_of_nonneg_left hsin hdpos.le]

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- Integrate the derivative cone all the way to the apex. The error can be chosen
before the radius, uniformly in the angle of the parameter ray. -/
theorem radial_position_cone {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    {δ : ℝ} (hδ : 0 < δ) :
    let b := (arctan mR-arctan mL)/π
    ∃ r > 0, ∀ z : ℂ, z.im < 0 → ‖z‖ ≤ r →
      let θ := b*lowerAngle z + arctan mR
      let q := Complex.exp (-(θ : ℂ)*Complex.I)*(C.F z-C.F 0)/z
      0 < q.re ∧ |q.im| ≤ δ*q.re := by
  intro b
  let e := min (π/3) (δ/2)
  have he : 0 < e := lt_min (by positivity) (half_pos hδ)
  obtain ⟨r, hr, hphase⟩ := Metric.tendsto_nhdsWithin_nhds.mp (C.derivative_phase hg hs) e he
  refine ⟨r/2, half_pos hr,?_⟩
  intro z hz hzr θ q
  have hn : z ≠ 0 := fun h => by simp [h] at hz
  let U := Complex.exp (-(θ : ℂ)*Complex.I)
  let f (t : ℝ) := U*(C.F (t • z)-C.F 0)/z
  let D (t : ℝ) := U*deriv C.F (t • z)
  have hcf : Continuous f := by unfold f; fun_prop
  have f₀ : f 0 = 0 := by simp [f]
  have f₁ : f 1 = q := by simp [f,q,U]
  have dz (t : ℝ) (ht : 0 < t) : (t • z).im < 0 := by
    simp only [Complex.real_smul,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]; exact mul_neg_of_pos_of_neg ht hz
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (D t) t := by
    have H := (((C.analytic _ (dz t ht)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      (f := fun s : ℝ => s • z) t ((hasDerivAt_id t).smul_const z))
    apply (((H.sub_const _).const_mul U).div_const z).congr_deriv
    change U*((1:ℝ) • z * deriv C.F (t • z))/z = _
    dsimp [D]; field_simp
  have hD (t : ℝ) (ht : t ∈ Ioo 0 1) : 0 < (D t).re ∧ |(D t).im| ≤ δ*(D t).re := by
    have hnorm : ‖t • z‖ < r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht.1]
      nlinarith [mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)]
    have H := hphase (dz t ht.1) (by rwa [dist_zero_right])
    rw [Real.dist_eq,lowerAngle_smul ht.1] at H
    refine derivative_rotation_cone (δ := δ) ?_ hδ ?_
    · change deriv C.F (t • z) ≠ 0
      exact fun he => (C.deriv_re _ (dz t ht.1)).ne' (congrArg Complex.re he)
    · change |(deriv C.F (t • z)).arg - (b*lowerAngle z + arctan mR)| ≤ e
      rw [← sub_sub]; exact H.le
  have hm := strictMonoOn_of_deriv_pos (convex_Icc 0 1) (Complex.continuous_re.comp hcf).continuousOn
    (fun t ht => by
      have ht' : t ∈ Ioo (0:ℝ) 1 := interior_Icc (a := (0:ℝ)) (b := 1) ▸ ht
      have H := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hf t ht'.1)).deriv
      exact H ▸ (hD t ht').1)
  have hpos := hm (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one
  simp only [Function.comp_apply,f₀,f₁,Complex.zero_re] at hpos
  refine ⟨hpos, abs_le.mpr ⟨?_,?_⟩⟩
  · let A (t : ℝ) := δ*(f t).re + (f t).im
    have hcA : Continuous A := ((Complex.continuous_re.comp hcf).const_mul _).add (Complex.continuous_im.comp hcf)
    have hA := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcA.continuousOn
      (fun t ht => by
        have h := hf t ((interior_Icc (a := (0:ℝ)) (b := 1) ▸ ht).1)
        exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul δ).add
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)).hasDerivWithinAt)
      (fun t ht => by have h := (abs_le.mp (hD t (interior_Icc (a := (0:ℝ)) (b := 1) ▸ ht)).2).1; change 0 ≤ δ*(D t).re+(D t).im; linarith)
    have H := hA (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp [A,f₀,f₁] at H; linarith
  · let A (t : ℝ) := δ*(f t).re - (f t).im
    have hcA : Continuous A := ((Complex.continuous_re.comp hcf).const_mul _).sub (Complex.continuous_im.comp hcf)
    have hA := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1) hcA.continuousOn
      (fun t ht => by
        have h := hf t ((interior_Icc (a := (0:ℝ)) (b := 1) ▸ ht).1)
        exact (((Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul δ).sub
          (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h)).hasDerivWithinAt)
      (fun t ht => by have h := (abs_le.mp (hD t (interior_Icc (a := (0:ℝ)) (b := 1) ▸ ht)).2).2; change 0 ≤ δ*(D t).re-(D t).im; linarith)
    have H := hA (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    simp [A,f₀,f₁] at H; linarith

end CornerChart
end Muskat.Proof
