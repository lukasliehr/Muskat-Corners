/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0, see LICENSE and NOTICE.
Authors: Will (Ziang) Li
-/
module

public import Mathlib

@[expose] public section

/-! # Integral winding of continuous plane loops

The log-lift construction and perturbation lemma are adapted from
Will (Ziang) Li's NoWanderingDomains/Analysis/Winding/Basic.lean, commit
0a6497b0cc9ed39a6a705bf013449635894b56d0. The statements are specialized
to the winding properties used for the hydraulic coordinate.
-/

open Complex Set unitInterval

namespace Muskat.Proof

/-- `L` is a continuous logarithm lift of `γ`: pointwise `exp (L t) = γ t`. -/
def IsLogLiftOf (L γ : C(I, ℂ)) : Prop :=
  ∀ t : I, Complex.exp (L t) = γ t

/-- Continuous nonvanishing curves on the interval admit continuous
logarithm lifts: lift the unimodular part `γ/‖γ‖` through the circle
covering `Circle.exp` (path lifting for covering maps) and add
`Real.log ‖γ‖`. -/
theorem exists_isLogLiftOf (γ : C(I, ℂ)) (hγ : ∀ t : I, γ t ≠ 0) :
    ∃ L : C(I, ℂ), IsLogLiftOf L γ := by
  have hnz : ∀ t : I, ‖γ t‖ ≠ 0 := fun t => norm_ne_zero_iff.2 (hγ t)
  have hden : ∀ t : I, (‖γ t‖ : ℂ) ≠ 0 := fun t => Complex.ofReal_ne_zero.2 (hnz t)
  have hmem : ∀ t : I, γ t / (‖γ t‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := by
    intro t
    rw [mem_sphere_zero_iff_norm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
      div_self (hnz t)]
  have hcont : Continuous fun t : I => γ t / (‖γ t‖ : ℂ) :=
    γ.continuous.div (Complex.continuous_ofReal.comp γ.continuous.norm) hden
  obtain ⟨θ, hθ, -⟩ := Circle.isCoveringMap_exp.exists_path_lifts
    (⟨fun t => ⟨γ t / (‖γ t‖ : ℂ), hmem t⟩, hcont.subtype_mk _⟩ : C(I, Circle))
    (Complex.arg (γ 0 / (‖γ 0‖ : ℂ)))
    (Circle.exp_arg ⟨γ 0 / (‖γ 0‖ : ℂ), hmem 0⟩).symm
  refine ⟨⟨fun t => (Real.log ‖γ t‖ : ℂ) + (θ t : ℂ) * Complex.I, ?_⟩, ?_⟩
  · exact (Complex.continuous_ofReal.comp (γ.continuous.norm.log hnz)).add
      ((Complex.continuous_ofReal.comp θ.continuous).mul continuous_const)
  · intro t
    have h3 := congr_fun hθ t
    have h4 : (Circle.exp (θ t) : ℂ) = γ t / (‖γ t‖ : ℂ) :=
      congrArg (fun z : Circle => (z : ℂ)) h3
    rw [Circle.coe_exp] at h4
    change Complex.exp ((Real.log ‖γ t‖ : ℂ) + (θ t : ℂ) * Complex.I) = γ t
    rw [Complex.exp_add, h4, ← Complex.ofReal_exp, Real.exp_log (norm_pos_iff.mpr (hγ t)),
      mul_comm, div_mul_cancel₀ _ (hden t)]

/-- The increment of a logarithm lift over the interval does not depend on
the choice of lift: two lifts differ by a continuous function with values in
the discrete set `2πiℤ`, hence by a constant. -/
theorem isLogLiftOf_increment_eq {γ L₁ L₂ : C(I, ℂ)}
    (h₁ : IsLogLiftOf L₁ γ) (h₂ : IsLogLiftOf L₂ γ) :
    L₁ 1 - L₁ 0 = L₂ 1 - L₂ 0 := by
  have hexp1 : ∀ t : I, Complex.exp (L₁ t - L₂ t) = 1 := by
    intro t
    have hne : γ t ≠ 0 := by rw [← h₁ t]; exact Complex.exp_ne_zero _
    rw [Complex.exp_sub, h₁ t, h₂ t, div_self hne]
  have hE : ∀ t : I, Complex.exp (L₁ t - L₂ t - (L₁ 0 - L₂ 0)) = 1 := by
    intro t
    rw [Complex.exp_sub, hexp1 t, hexp1 0, div_one]
  have hmem : ∀ t : I, ∃ n : ℤ,
      L₁ t - L₂ t - (L₁ 0 - L₂ 0) = n * (2 * Real.pi * Complex.I) := by
    intro t
    exact Complex.exp_eq_one_iff.mp (hE t)
  have hnorm2pi : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
    rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  have key : ∀ t : I, ‖L₁ t - L₂ t - (L₁ 0 - L₂ 0)‖ < 2 * Real.pi →
      L₁ t - L₂ t = L₁ 0 - L₂ 0 := by
    intro t ht
    obtain ⟨n, hn⟩ := hmem t
    have hn0 : n = 0 := by
      by_contra h0
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs h0
      have h2 : ‖L₁ t - L₂ t - (L₁ 0 - L₂ 0)‖ = |(n : ℝ)| * (2 * Real.pi) := by
        rw [hn, norm_mul, Complex.norm_intCast, hnorm2pi]
      rw [h2] at ht
      nlinarith [Real.two_pi_pos]
    rw [hn0, Int.cast_zero, zero_mul] at hn
    exact sub_eq_zero.mp hn
  have hS : IsClopen {t : I | L₁ t - L₂ t = L₁ 0 - L₂ 0} := by
    constructor
    · exact isClosed_eq ((map_continuous L₁).sub (map_continuous L₂)) continuous_const
    · have hset : {t : I | L₁ t - L₂ t = L₁ 0 - L₂ 0} =
          {t : I | ‖L₁ t - L₂ t - (L₁ 0 - L₂ 0)‖ < 2 * Real.pi} := by
        ext t
        simp only [mem_setOf_eq]
        constructor
        · intro h
          rw [h, sub_self, norm_zero]
          exact Real.two_pi_pos
        · exact key t
      rw [hset]
      exact isOpen_lt
        ((((map_continuous L₁).sub (map_continuous L₂)).sub continuous_const).norm)
        continuous_const
  have huniv : {t : I | L₁ t - L₂ t = L₁ 0 - L₂ 0} = univ :=
    hS.eq_univ ⟨0, rfl⟩
  have h1 : L₁ 1 - L₂ 1 = L₁ 0 - L₂ 0 := by
    have hmem1 : (1 : I) ∈ {t : I | L₁ t - L₂ t = L₁ 0 - L₂ 0} := by
      rw [huniv]; trivial
    exact hmem1
  linear_combination h1

/-- The shifted curve `γ − q` as a continuous map. -/
noncomputable def shiftedCurve (γ : C(I, ℂ)) (q : ℂ) : C(I, ℂ) :=
  γ - ContinuousMap.const I q

open Classical in
/-- **Winding number** of a curve about a point, through logarithm lifts:
the unique integer `m` with `L 1 − L 0 = 2πi·m` for every logarithm lift `L`
of `γ − q`, when such an integer exists (it does exactly when `γ` is closed
and avoids `q`); junk value `0` otherwise. -/
noncomputable def windingNumber (γ : C(I, ℂ)) (q : ℂ) : ℤ :=
  if h : ∃ m : ℤ, ∀ L : C(I, ℂ), IsLogLiftOf L (shiftedCurve γ q) →
      L 1 - L 0 = 2 * Real.pi * Complex.I * m
  then h.choose else 0

/-- The defining property of the winding number: for a closed curve avoiding
`q`, every logarithm lift of `γ − q` increments by `2πi` times the winding
number. -/
theorem windingNumber_spec {γ : C(I, ℂ)} {q : ℂ}
    (hcl : γ 0 = γ 1) (hq : ∀ t : I, γ t ≠ q)
    {L : C(I, ℂ)} (hL : IsLogLiftOf L (shiftedCurve γ q)) :
    L 1 - L 0 = 2 * Real.pi * Complex.I * windingNumber γ q := by
  have happ : ∀ t : I, shiftedCurve γ q t = γ t - q := by
    intro t
    simp [shiftedCurve]
  have hδ : ∀ t : I, shiftedCurve γ q t ≠ 0 := by
    intro t
    rw [happ t]
    exact sub_ne_zero.mpr (hq t)
  obtain ⟨L₀, hL₀⟩ := exists_isLogLiftOf (shiftedCurve γ q) hδ
  have hδcl : shiftedCurve γ q 1 = shiftedCurve γ q 0 := by
    rw [happ 0, happ 1, hcl]
  have hexp : Complex.exp (L₀ 1 - L₀ 0) = 1 := by
    rw [Complex.exp_sub, hL₀ 1, hL₀ 0, hδcl, div_self (hδ 0)]
  obtain ⟨m₀, hm₀⟩ := Complex.exp_eq_one_iff.mp hexp
  have hP : ∃ m : ℤ, ∀ L' : C(I, ℂ), IsLogLiftOf L' (shiftedCurve γ q) →
      L' 1 - L' 0 = 2 * Real.pi * Complex.I * m := by
    refine ⟨m₀, fun L' hL' => ?_⟩
    rw [isLogLiftOf_increment_eq hL' hL₀, hm₀]
    ring
  have hwn : windingNumber γ q = hP.choose := by
    unfold windingNumber
    exact dif_pos hP
  rw [hwn]
  exact hP.choose_spec L hL

/-- **Winding stability**: a uniform perturbation smaller than the distance
to the base point does not change the winding number (divide the shifted
curves; the quotient stays in the disk about `1`, where a logarithm branch
lifts continuously). -/
theorem windingNumber_eq_of_dist_lt {γ₁ γ₂ : C(I, ℂ)} {q : ℂ}
    (hcl₁ : γ₁ 0 = γ₁ 1) (hcl₂ : γ₂ 0 = γ₂ 1)
    (h : ∀ t : I, ‖γ₂ t - γ₁ t‖ < ‖γ₁ t - q‖) :
    windingNumber γ₁ q = windingNumber γ₂ q := by
  have hne₁ : ∀ t : I, γ₁ t ≠ q := by
    intro t h'
    have h0 := h t
    rw [h', sub_self, norm_zero] at h0
    exact absurd h0 (not_lt.mpr (norm_nonneg _))
  have hne₁' : ∀ t : I, γ₁ t - q ≠ 0 := fun t => sub_ne_zero.mpr (hne₁ t)
  have hne₂ : ∀ t : I, γ₂ t ≠ q := by
    intro t h'
    have h0 := h t
    rw [h', norm_sub_rev] at h0
    exact lt_irrefl _ h0
  -- the quotient curve `(γ₂ - q)/(γ₁ - q)` stays in the disk about `1`
  have hcont_u : Continuous fun t : I => (γ₂ t - q) / (γ₁ t - q) :=
    (γ₂.continuous.sub continuous_const).div
      (γ₁.continuous.sub continuous_const) fun t => hne₁' t
  obtain ⟨u, hu_apply⟩ : ∃ u : C(I, ℂ), ∀ t : I,
      u t = (γ₂ t - q) / (γ₁ t - q) :=
    ⟨⟨fun t => (γ₂ t - q) / (γ₁ t - q), hcont_u⟩, fun t => rfl⟩
  have hu_near : ∀ t : I, ‖u t - 1‖ < 1 := by
    intro t
    have h1 : u t - 1 = (γ₂ t - γ₁ t) / (γ₁ t - q) := by
      rw [hu_apply t, div_sub_one (hne₁' t)]
      ring_nf
    rw [h1, norm_div]
    exact (div_lt_one (norm_pos_iff.mpr (hne₁' t))).mpr (h t)
  have hu_re : ∀ t : I, 0 < (u t).re := by
    intro t
    have h1 : |(u t).re - 1| ≤ ‖u t - 1‖ := by
      have h2 := Complex.abs_re_le_norm (u t - 1)
      simpa [Complex.sub_re, Complex.one_re] using h2
    have h3 := abs_lt.mp (lt_of_le_of_lt h1 (hu_near t))
    linarith [h3.1]
  have hu_ne : ∀ t : I, u t ≠ 0 := by
    intro t h'
    have h2 := hu_re t
    rw [h'] at h2
    simp at h2
  -- a continuous logarithm of the quotient
  have hcont_log : Continuous fun t : I => Complex.log (u t) := by
    rw [continuous_iff_continuousAt]
    intro t
    exact ContinuousAt.clog u.continuous.continuousAt
      (Complex.mem_slitPlane_iff.mpr (Or.inl (hu_re t)))
  obtain ⟨Lu, hLu_apply⟩ : ∃ Lu : C(I, ℂ), ∀ t : I,
      Lu t = Complex.log (u t) :=
    ⟨⟨fun t => Complex.log (u t), hcont_log⟩, fun t => rfl⟩
  have hshift₁ : ∀ t : I, shiftedCurve γ₁ q t = γ₁ t - q := fun t => rfl
  have hshift₂ : ∀ t : I, shiftedCurve γ₂ q t = γ₂ t - q := fun t => rfl
  -- lift of the first shifted curve; add the quotient logarithm to lift
  -- the second
  obtain ⟨L₁, hL₁⟩ := exists_isLogLiftOf (shiftedCurve γ₁ q)
    (fun t => by rw [hshift₁ t]; exact hne₁' t)
  have hL₂ : IsLogLiftOf (L₁ + Lu) (shiftedCurve γ₂ q) := by
    intro t
    have happ : (L₁ + Lu) t = L₁ t + Lu t := rfl
    rw [happ, Complex.exp_add, hL₁ t, hLu_apply t,
      Complex.exp_log (hu_ne t), hshift₁ t, hshift₂ t, hu_apply t,
      mul_comm]
    exact div_mul_cancel₀ _ (hne₁' t)
  have hspec₁ := windingNumber_spec hcl₁ hne₁ hL₁
  have hspec₂ := windingNumber_spec hcl₂ hne₂ hL₂
  -- the quotient is a closed curve, so its logarithm has zero increment
  have hu01 : u 1 = u 0 := by
    rw [hu_apply 1, hu_apply 0, ← hcl₁, ← hcl₂]
  have hincr : (L₁ + Lu) 1 - (L₁ + Lu) 0 = L₁ 1 - L₁ 0 := by
    have e1 : (L₁ + Lu) 1 = L₁ 1 + Lu 1 := rfl
    have e0 : (L₁ + Lu) 0 = L₁ 0 + Lu 0 := rfl
    rw [e1, e0, hLu_apply 1, hLu_apply 0, hu01]
    ring
  rw [hspec₂, hspec₁] at hincr
  have hcast := mul_left_cancel₀ Complex.two_pi_I_ne_zero hincr
  exact_mod_cast hcast.symm

end Muskat.Proof
