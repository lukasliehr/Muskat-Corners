module

public import Muskat.Two.WedgeMoment

@[expose] public section

/-! A non-affine flank is visible after either available short time step. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two.FrameFamily

variable {a b : ℝ} {S : TwoFluid (Icc a b)} {t₀ : Icc a b} {x₀ : ℝ}

/-- The right test flank has a definite defect from every affine function
after an elapsed physical time σr, in either available direction. The scale
threshold is chosen after σ, while the defect coefficient is fixed first. -/
theorem wedgeBend (F : FrameFamily S t₀ x₀) {p q : ℝ} (hw : F.WedgeAt p q) (hpq : p ≠ q)
    (hab : a < b) (hμ : S.μLower = S.μUpper) :
    ∃ k > 0, ∃ d > 0, ∀ σ ∈ Ioc 0 d, ∃ ρ > 0, ∀ r ∈ Ioc 0 ρ, ∀ t ∈ Icc a b,
      |t-t₀| = σ*r → ∀ A B : ℝ, ¬∀ x ∈ Icc (1:ℝ) 2, |F.graph r t x - (A+B*x)| ≤ k*σ := by
  let c := equalStreamCoeff S
  have hc : c ≠ 0 := by
    exact div_ne_zero (sub_ne_zero.mpr S.stable.ne') (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) S.viscosities.1.ne')
  obtain ⟨η,hη₀,haff,hnon⟩ := wedgeFlux_test hpq hc
  let M := ∫ x, deriv η x*nonlinearTrace c (wedge p q) x
  have hM : 0 < |M| := abs_pos.mpr hnon
  have hη := Proof.testOn_mono hη₀ (subset_univ _)
  let N := ∫ x, ‖η x‖
  have hN : 0 ≤ N := integral_nonneg (fun _ => norm_nonneg _)
  let k := |M|/(4*(1+N))
  have hk : 0 < k := by dsimp [k]; positivity
  obtain ⟨d,hd,hflux⟩ := F.wedgeMoment hw hab hμ hη (div_pos hM (by norm_num : (0:ℝ)<4))
  refine ⟨k,hk,d,hd,?_⟩
  intro σ hσ
  have hW : (∫ x, η x*wedge p q x) = 0 := by
    rw [← haff 0 q]
    congr 1
    funext x
    by_cases h : η x = 0
    · simp [h]
    · have hpos := (hη₀.2.2 (subset_tsupport _ h)).1
      simp [wedge,show ¬x < 0 by linarith]
  have hlim := hw.initial_moment hη
  rw [hW] at hlim
  have epos : 0 < σ*|M|/4 := by have := hσ.1; positivity
  obtain ⟨δ,hδ,hi⟩ := (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp
    (Metric.tendsto_nhds.mp hlim (σ*|M|/4) epos)
  refine ⟨min δ d,lt_min hδ hd,?_⟩
  intro r hr t ht htime A B hfit
  have hr' : r ∈ Ioc 0 d := ⟨hr.1,(le_min_iff.mp hr.2).2⟩
  have hI : uIcc (t₀:ℝ) t ⊆ Icc a b := uIcc_subset_Icc t₀.2 ht
  have hu (u : ℝ) (hu : u ∈ uIcc (t₀:ℝ) t) : |F.momentFlux η r u - M| < |M|/4 := by
    apply hflux r hr' u (hI hu)
    exact (abs_sub_left_of_mem_uIcc hu).trans (htime.trans_le (mul_le_mul_of_nonneg_right hσ.2 hr.1.le))
  have hE := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (t₀:ℝ)) (b := t) (f := fun u => F.momentFlux η r u-M) (C := |M|/4)
    (fun u hu' => (hu u (uIoc_subset_uIcc hu')).le)
  have hcF := (F.momentFlux_continuous hη hr.1).mono hI
  rw [intervalIntegral.integral_sub hcF.intervalIntegrable intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,Real.norm_eq_abs,htime] at hE
  have hest : |F.moment η r t - F.moment η r t₀ + (t-t₀)/r*M| ≤ |M|/4*σ := by
    rw [F.moment_integrated hab hμ hη hr.1 t₀.2 ht]
    rw [show -(∫ u in (t₀:ℝ)..t,F.momentFlux η r u)/r+(t-t₀)/r*M =
      -((∫ u in (t₀:ℝ)..t,F.momentFlux η r u)-(t-t₀)*M)/r by ring,abs_div,abs_neg,abs_of_pos hr.1]
    exact (div_le_iff₀ hr.1).mpr (hE.trans_eq (by ring))
  have hstart := hi (show r ∈ Ioc 0 δ from ⟨hr.1,(le_min_iff.mp hr.2).1⟩)
  rw [dist_zero_right,Real.norm_eq_abs] at hstart
  have hid : |(t-t₀)/r*M| = σ*|M| := by
    rw [abs_mul,abs_div,abs_of_pos hr.1,htime,mul_div_cancel_right₀ _ hr.1.ne']
  have hend : σ*|M|/2 ≤ |F.moment η r t| := by
    have hh := abs_sub (F.moment η r t-F.moment η r t₀ + (t-t₀)/r*M)
      (F.moment η r t-F.moment η r t₀)
    rw [add_sub_cancel_left,hid] at hh
    linarith [abs_sub (F.moment η r t) (F.moment η r t₀)]
  obtain ⟨L,hL⟩ := S.lipschitz
  have hG := (F.graph_lipschitz hr.1 (hL t ht)).continuous
  have hiη := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  have hGη : Integrable (fun x => η x*F.graph r t x) :=
    (hη.1.continuous.mul hG).integrable_of_hasCompactSupport hη.2.1.mul_right
  have hlη : Integrable (fun x => η x*(A+B*x)) :=
    (hη.1.continuous.mul (continuous_const.add (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport hη.2.1.mul_right
  have hupp : |F.moment η r t| ≤ N*(k*σ) := by
    have he : F.moment η r t = ∫ x, η x*(F.graph r t x-(A+B*x)) := by
      simp only [moment,mul_sub,integral_sub hGη hlη,haff,sub_zero]
    rw [he,← integral_mul_const]
    change ‖∫ x, η x*(F.graph r t x-(A+B*x))‖ ≤ _
    apply norm_integral_le_of_norm_le (hiη.norm.mul_const (k*σ)) (.of_forall ?_)
    intro x
    by_cases hx : η x = 0
    · simp [hx]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hfit x (Ioo_subset_Icc_self (hη₀.2.2 (subset_tsupport _ hx)))) (norm_nonneg _)
  have hkn : N*k < |M|/2 := by dsimp [k]; rw [mul_div_assoc',div_lt_iff₀ (by positivity)]; nlinarith
  nlinarith [mul_lt_mul_of_pos_right hkn hσ.1]

end Muskat.Two.FrameFamily
