module

public import Muskat.Two.AngularRadial

@[expose] public section

/-! # Elimination of singular modes and high-degree modes by growth -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory
open scoped Topology Interval

namespace Muskat.Two.AngularRadial

theorem arc_continuous (m k : ℝ) (A : ℂ) : Continuous (arc m k A) :=
  (stretch_continuous m).comp (continuous_const.mul (unitPhase_continuous.comp (continuous_const.mul continuous_id)))

theorem pair_bound (m : ℝ) (z w : ℂ) : |pair m z w| ≤ (|m|+|m⁻¹|)*‖z‖*‖w‖ := by
  apply (abs_add_le ..).trans
  simp only [abs_mul,div_eq_mul_inv]
  have h₁ := mul_le_mul (Complex.abs_re_le_norm z) (Complex.abs_re_le_norm w) (abs_nonneg _) (norm_nonneg _)
  have h₂ := mul_le_mul (Complex.abs_im_le_norm z) (Complex.abs_im_le_norm w) (abs_nonneg _) (norm_nonneg _)
  nlinarith only [mul_le_mul_of_nonneg_left h₁ (abs_nonneg m),mul_le_mul_of_nonneg_left h₂ (abs_nonneg m⁻¹)]

/-- A polynomial growth bound on the solution bounds every fixed angular
projection by the same growth power. -/
theorem projection_growth {f : ℂ → ℂ} {G P : ℝ}
    (hg : ∀ t θ, ‖f (logPoint t θ)‖ ≤ G*(1+Real.exp (P*t)))
    (m k : ℝ) (A : ℂ) (a b : ℝ) :
    ∃ B, ∀ t, |projection f m k A a b t| ≤ B*(1+Real.exp (P*t)) := by
  obtain ⟨M,hM⟩ := isCompact_uIcc.exists_bound_of_continuousOn ((arc_continuous m k A).continuousOn (s:=[[a,b]]))
  refine ⟨(|m|+|m⁻¹|)*G*M*|b-a|,fun t => ?_⟩
  change ‖∫ θ in a..b, pair m (f (logPoint t θ)) (arc m k A θ)‖ ≤ _
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=fun θ => pair m (f (logPoint t θ)) (arc m k A θ)) (C:=(|m|+|m⁻¹|)*(G*(1+Real.exp (P*t)))*M) (fun θ hθ => ?_)).trans
  · ring_nf; rfl
  · exact (pair_bound ..).trans (mul_le_mul
      (mul_le_mul_of_nonneg_left (hg t θ) (by positivity)) (hM θ (uIoc_subset_uIcc hθ))
      (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hg t θ))))

/-- Exponential projection laws and a two-sided polynomial bound select the
frequencies in the closed interval from zero to the growth exponent. -/
theorem excluded {A k P : ℝ} (hP : 0 ≤ P) (bound : ∃ B, ∀ t : ℝ,
    |Real.exp (k*t)*A| ≤ B*(1+Real.exp (P*t))) (h : k < 0 ∨ P < k) : A=0 := by
  obtain ⟨B,hB⟩ := bound
  have H (t : ℝ) : |A| ≤ B*(Real.exp (-k*t)+Real.exp ((P-k)*t)) := by
    have hh := mul_le_mul_of_nonneg_left (hB t) (Real.exp_pos (-k*t)).le
    rw [abs_mul,abs_of_pos (Real.exp_pos _),← mul_assoc,← Real.exp_add,show -k*t+k*t=0 by ring,Real.exp_zero,one_mul] at hh
    rw [show (P-k)*t = -k*t+P*t by ring,Real.exp_add]; nlinarith only [hh]
  have zero {l : Filter ℝ} [NeBot l] (h₁ : Tendsto (fun t => Real.exp (-k*t)) l (𝓝 0))
      (h₂ : Tendsto (fun t => Real.exp ((P-k)*t)) l (𝓝 0)) : A=0 := by
    have hlim := (h₁.add h₂).const_mul B
    have H' := le_of_tendsto_of_tendsto' (tendsto_const_nhds (f:=l) (x:=|A|)) hlim H
    simpa using H'
  rcases h with hk|hk
  · exact zero (l:=atBot)
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by linarith)).mpr tendsto_id))
      (Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos (by linarith)).mpr tendsto_id))
  · exact zero (l:=atTop)
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith)))

theorem unitPhase_neg (x : ℝ) : unitPhase (-x) = starRingEnd ℂ (unitPhase x) := by
  unfold unitPhase;rw [← Complex.exp_conj];simp

theorem arc_reverse (m k : ℝ) (A : ℂ) (θ : ℝ) :
    arc m (-k) (starRingEnd ℂ A) θ = starRingEnd ℂ (arc m k A θ) := by
  simp only [arc,neg_mul,unitPhase_neg,← map_mul]
  apply Complex.ext <;> simp [stretch] <;> ring

/-- A continuous log-polar solution on consecutive sectors with matching
physical traces and polynomial growth. -/
structure Solution where
  value : ℂ → ℂ
  continuous : Continuous value
  a : ℝ
  b : ℝ
  c : ℝ
  left : ℝ
  right : ℝ
  left_ne : left ≠ 0
  right_ne : right ≠ 0
  ab : a ≤ b
  bc : b ≤ c
  analytic_left : DifferentiableOn ℂ (fun z => stretch left⁻¹ (value z)) {z | z.im ∈ Ioo a b}
  analytic_right : DifferentiableOn ℂ (fun z => stretch right⁻¹ (value z)) {z | z.im ∈ Ioo b c}
  periodic : ∀ t, value (logPoint t a)=value (logPoint t c)
  power : ℝ
  power_nonnegative : 0 ≤ power
  growth : ∃ G, ∀ t θ, ‖value (logPoint t θ)‖ ≤ G*(1+Real.exp (power*t))

namespace Solution
variable (S : Solution)

def moment (k : ℝ) (A B : ℂ) (t : ℝ) : ℝ :=
  projection S.value S.left k A S.a S.b t + projection S.value S.right k B S.b S.c t

theorem moment_law {k : ℝ} (A B : ℂ)
    (hb : arc S.left k A S.b=arc S.right k B S.b)
    (hc : arc S.left k A S.a=arc S.right k B S.c) (t : ℝ) :
    S.moment k A B t = Real.exp (k*t)*S.moment k A B 0 := by
  have H := conserved S.continuous S.left_ne S.right_ne S.ab S.bc S.analytic_left S.analytic_right
    A B hb hc S.periodic 0 t
  change Real.exp (-k*t)*S.moment k A B t = Real.exp (-k*0)*S.moment k A B 0 at H
  simp only [mul_zero,Real.exp_zero,one_mul] at H
  rw [← H,← mul_assoc,← Real.exp_add,show k*t+-k*t=0 by ring,Real.exp_zero,one_mul]

theorem moment_vanish {k : ℝ} (A B : ℂ)
    (hb : arc S.left k A S.b=arc S.right k B S.b)
    (hc : arc S.left k A S.a=arc S.right k B S.c)
    (h : k < 0 ∨ S.power < k) (t : ℝ) : S.moment k A B t = 0 := by
  rw [S.moment_law A B hb hc]
  suffices hh : S.moment k A B 0=0 by rw [hh,mul_zero]
  apply excluded S.power_nonnegative _ h
  obtain ⟨G,hG⟩ := S.growth
  obtain ⟨L,hL⟩ := projection_growth hG S.left k A S.a S.b
  obtain ⟨R,hR⟩ := projection_growth hG S.right k B S.b S.c
  refine ⟨L+R,fun t => ?_⟩
  rw [← S.moment_law A B hb hc,moment,add_mul]
  exact (abs_add_le ..).trans (add_le_add (hL t) (hR t))

end Solution
end Muskat.Two.AngularRadial
