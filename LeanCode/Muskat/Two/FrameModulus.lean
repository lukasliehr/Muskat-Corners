module

public import Muskat.Two.FrameFamily

@[expose] public section

/-! Uniform continuity of the graph in the rescaled time variable. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

theorem average_close_to_center {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)
    {δ ξ : ℝ} {β : ℝ → ℝ} (hβ : IsTestOn univ β) (hn : ∀ x, 0 ≤ β x)
    (hi : ∫ x, β x = 1) (hs : tsupport β ⊆ Icc (ξ-δ) (ξ+δ)) :
    |(∫ x, β x*g x)-g ξ| ≤ L*δ := by
  have hint : Integrable (fun x => β x*g x) := (hβ.1.continuous.mul hg.continuous).integrable_of_hasCompactSupport (μ := volume) hβ.2.1.mul_right
  have hiβ := hβ.1.continuous.integrable_of_hasCompactSupport (μ := volume) hβ.2.1
  have he : (∫ x, β x*g x)-g ξ = ∫ x, β x*(g x-g ξ) := by
    simp only [mul_sub,integral_sub hint (hiβ.mul_const _),integral_mul_const,hi,one_mul]
  rw [he]
  calc
    _ ≤ ∫ x, β x*(L*δ) := by
      change ‖∫ x, β x*(g x-g ξ)‖ ≤ _
      apply norm_integral_le_of_norm_le (hiβ.mul_const ((L:ℝ)*δ)) (.of_forall ?_)
      intro x
      by_cases hx : β x = 0
      · simp [hx]
      · have hb := hs (subset_tsupport _ hx)
        have hδ : |x-ξ| ≤ δ := abs_le.mpr ⟨by linarith [hb.1],by linarith [hb.2]⟩
        have h := hg.dist_le_mul x ξ
        simp only [Real.dist_eq] at h
        rw [norm_mul,Real.norm_eq_abs (β x),abs_of_nonneg (hn x)]
        exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hδ L.2)) (hn x)
    _ = _ := by rw [integral_mul_const,hi,one_mul]

theorem first_crossing {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (h0 : f 0 < 1) (h1 : 1 ≤ f 1) :
    ∃ v ∈ Icc (0:ℝ) 1, f v = 1 ∧ ∀ s ∈ Icc 0 v, f s ≤ 1 := by
  let K := {v ∈ Icc (0:ℝ) 1 | f v = 1}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hc continuousOn_const) inter_subset_left
  obtain ⟨w,hw,hw'⟩ := intermediate_value_Icc zero_le_one hc (show 1 ∈ Icc (f 0) (f 1) from ⟨h0.le,h1⟩)
  obtain ⟨v,hv,hmin⟩ := hK.exists_isMinOn (show K.Nonempty from ⟨w,hw,hw'⟩) continuous_id.continuousOn
  refine ⟨v,hv.1,hv.2,?_⟩
  intro s hs
  by_contra! hh
  have hsub : Icc 0 s ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc_right (hs.2.trans hv.1.2)
  obtain ⟨u,hu,hu'⟩ := intermediate_value_Icc hs.1 (hc.mono hsub) ⟨h0.le,hh.le⟩
  have hmin' : v ≤ u := hmin ⟨hsub hu,hu'⟩
  have : s = v := le_antisymm hs.2 (hmin'.trans hu.2)
  rw [this,hv.2] at hh
  exact hh.false

namespace FrameFamily

variable {a b : ℝ} {S : TwoFluid (Icc a b)} {t₀ : Icc a b} {x₀ : ℝ}

theorem graph_increment_of_center_bound (F : FrameFamily S t₀ x₀) (hab : a < b)
    (hμ : S.μLower = S.μUpper) {B ε : ℝ} (_hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ σ > 0, ∀ {r t : ℝ}, 0 < r → t ∈ Icc a b → |t-t₀| ≤ σ*r →
      (∀ u ∈ uIcc (t₀:ℝ) t, |F.graph r u 0| ≤ 1) →
      ∀ ξ : ℝ, |ξ| ≤ B → |F.graph r t ξ-F.graph r t₀ ξ| < ε := by
  obtain ⟨L,hL⟩ := S.lipschitz
  let δ := ε/(8*((L:ℝ)+1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let β : ContDiffBump (0:ℝ) := ⟨δ/2,δ,by linarith,by linarith⟩
  let η := β.normed volume
  have hη : IsTestOn univ η := ⟨β.contDiff_normed,β.hasCompactSupport_normed,subset_univ _⟩
  let M := ∫ x, ‖deriv η x‖
  have hM : 0 ≤ M := integral_nonneg (fun _ => norm_nonneg _)
  let A := (B+δ) + (1+(L:ℝ)*(B+δ))
  obtain ⟨K,hK⟩ := renormalizedStream_bounded (isCompact_closedBall (0:ℂ) A) (equalStreamCoeff S)
  let σ := ε/(2*(1+|K| * M))
  have hσ : 0 < σ := by dsimp [σ]; positivity
  refine ⟨σ,hσ,?_⟩
  intro r t hr ht htt hcent ξ hξ
  let k := fun x => η (x-ξ)
  have hk := translated_test hη ξ
  have hki : ∫ x, k x = 1 := by simpa only [k,integral_sub_right_eq_self] using β.integral_normed (μ := volume)
  have hkn (x : ℝ) : 0 ≤ k x := β.nonneg_normed _
  have hks : tsupport k ⊆ Icc (ξ-δ) (ξ+δ) := by
    apply closure_minimal _ isClosed_Icc
    intro x hx
    have hh : x-ξ ∈ Function.support η := hx
    rw [show Function.support η = Metric.ball 0 δ from β.support_normed_eq] at hh
    have hh' : |x-ξ| < δ := by simpa only [mem_ball_zero_iff,Real.norm_eq_abs] using hh
    exact ⟨by linarith [(abs_lt.mp hh').1],by linarith [(abs_lt.mp hh').2]⟩
  have bounds (u : ℝ) (hu : u ∈ uIcc (t₀:ℝ) t) : |F.momentFlux k r u| ≤ |K| * M := by
    let V := nonlinearTrace (equalStreamCoeff S) (F.graph r u)
    have hI : u ∈ Icc a b := uIcc_subset_Icc t₀.2 ht hu
    have hg := F.graph_lipschitz hr (hL u hI)
    have hn (y : ℝ) (hy : deriv k y ≠ 0) :
        |V y| ≤ |K| := by
      have hy' := hks (tsupport_deriv_subset (subset_tsupport _ hy))
      have hxy : |y| ≤ B+δ := abs_le.mpr ⟨by linarith [hy'.1,(abs_le.mp hξ).1],by linarith [hy'.2,(abs_le.mp hξ).2]⟩
      have hh := hg.dist_le_mul y 0
      simp only [Real.dist_eq,sub_zero] at hh
      have hbound : |F.graph r u y| ≤ 1+(L:ℝ)*(B+δ) := by
        have h := abs_sub (F.graph r u y-F.graph r u 0) (-F.graph r u 0)
        simp only [sub_neg_eq_add,sub_add_cancel,abs_neg] at h
        exact h.trans (by rw [add_comm 1]; exact add_le_add (hh.trans (mul_le_mul_of_nonneg_left hxy L.2)) (hcent u hu))
      have hplot : (⟨y,F.graph r u y⟩ : ℂ) ∈ Metric.closedBall 0 A := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add hxy hbound)
      exact (hK _ hplot _ hg.continuous).trans (le_abs_self _)
    have hd := deriv_test hk
    have hi := hd.1.continuous.integrable_of_hasCompactSupport (μ := volume) hd.2.1
    have hm : (∫ x, ‖deriv k x‖) = M := by
      simp only [k,deriv_comp_sub_const,M,integral_sub_right_eq_self (fun x => ‖deriv η x‖)]
    change ‖∫ x, deriv k x*V x‖ ≤ _
    rw [← hm,← integral_const_mul]
    apply norm_integral_le_of_norm_le (hi.norm.const_mul _) (.of_forall ?_)
    intro x
    change ‖deriv k x*V x‖ ≤ |K| * ‖deriv k x‖
    by_cases h : deriv k x = 0
    · simp [h]
    · rw [norm_mul,mul_comm |K|]
      exact mul_le_mul_of_nonneg_left (hn x h) (norm_nonneg _)
  have hm := F.moment_integrated hab hμ hk hr t₀.2 ht
  have hmul : |F.moment k r t-F.moment k r t₀| ≤ |K| * M*σ := by
    rw [hm,abs_div,abs_neg,abs_of_pos hr]
    apply (div_le_iff₀ hr).mpr
    have hh := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := F.momentFlux k r) (C := |K| * M) (fun u hu => bounds u (uIoc_subset_uIcc hu))
    rw [Real.norm_eq_abs] at hh
    calc
      _ ≤ _ := hh
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left htt (mul_nonneg (abs_nonneg K) hM)]
  have he₁ := average_close_to_center (F.graph_lipschitz hr (hL t ht)) hk hkn hki hks
  have he₂ := average_close_to_center (F.graph_lipschitz hr (hL _ t₀.2)) hk hkn hki hks
  change |F.moment k r t-F.graph r t ξ| ≤ (L:ℝ)*δ at he₁
  change |F.moment k r t₀-F.graph r t₀ ξ| ≤ (L:ℝ)*δ at he₂
  have herr : 2*(L:ℝ)*δ < ε/2 := by dsimp [δ]; rw [mul_div_assoc',div_lt_iff₀ (by positivity)]; nlinarith
  have herr' : |K| * M * σ < ε/2 := by
    dsimp [σ]; rw [mul_div_assoc',div_lt_iff₀ (by positivity)]; nlinarith
  apply abs_lt.mpr
  constructor <;> linarith [abs_le.mp he₁,abs_le.mp he₂,abs_le.mp hmul]

/-- A common modulus in scaled time, uniform in the chosen radius and
observation point on each bounded horizontal interval. This includes motion
backwards in time and initial points at either temporal endpoint. -/
theorem frameModulus (F : FrameFamily S t₀ x₀) (hab : a < b) (hμ : S.μLower = S.μUpper)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ σ > 0, ∀ {r t : ℝ}, 0 < r → t ∈ Icc a b → |t-t₀| ≤ σ*r →
      ∀ ξ : ℝ, |ξ| ≤ B → |F.graph r t ξ-F.graph r t₀ ξ| < ε := by
  obtain ⟨σ₀,hσ₀,h₀⟩ := F.graph_increment_of_center_bound hab hμ (B := 0) le_rfl (ε := 1) zero_lt_one
  obtain ⟨σ,hσ,h⟩ := F.graph_increment_of_center_bound hab hμ hB hε
  refine ⟨min σ₀ σ,lt_min hσ₀ hσ,?_⟩
  intro r t hr ht htime
  apply h hr ht (htime.trans (mul_le_mul_of_nonneg_right (min_le_right ..) hr.le))
  intro u hu
  by_contra! hbad
  let T (s : ℝ) := (t₀:ℝ)+s*(u-t₀)
  have hcT : Continuous T := continuous_const.add (continuous_id.mul continuous_const)
  have h00 : T 0 = t₀ := by simp [T]
  have h11 : T 1 = u := by simp [T]
  have huI := uIcc_subset_Icc t₀.2 ht hu
  have hinside : MapsTo T (Icc 0 1) (Icc a b) := by
    intro s hs
    change a ≤ (t₀:ℝ)+s*(u-t₀) ∧ (t₀:ℝ)+s*(u-t₀) ≤ b
    constructor
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr huI.1),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr t₀.2.1)]
    · nlinarith [mul_nonneg hs.1 (sub_nonneg.mpr huI.2),mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr t₀.2.2)]
  let Q (s : ℝ) := |F.graph r (T s) 0|
  have hctrl : ContinuousOn (fun t => F.graph r t 0) (Icc a b) :=
    continuousOn_iff_continuous_restrict.mpr ((F.graph_continuous hr).comp (continuous_id.prodMk continuous_const))
  have hcQ : ContinuousOn Q (Icc 0 1) := (hctrl.comp hcT.continuousOn hinside).abs
  obtain ⟨v,hv,hv',hpre⟩ := first_crossing hcQ (by simp [Q,h00,F.graph_initial_zero hr])
    (by simpa [Q,h11] using hbad.le)
  have hwithin : |T v-t₀| ≤ |u-t₀| := by
    change |(t₀:ℝ)+v*(u-t₀)-t₀| ≤ _
    rw [add_sub_cancel_left,abs_mul,abs_of_nonneg hv.1]
    exact mul_le_of_le_one_left (abs_nonneg _) hv.2
  have hstart : ∀ t ∈ uIcc (t₀:ℝ) (T v), |F.graph r t 0| ≤ 1 := by
    intro t ht
    have hh := intermediate_value_uIcc (a := 0) (b := v) hcT.continuousOn
    rw [h00,uIcc_of_le hv.1] at hh
    obtain ⟨s,hs,rfl⟩ := hh ht
    exact hpre s hs
  have hend := h₀ hr (hinside hv)
    (hwithin.trans ((abs_sub_left_of_mem_uIcc hu).trans (htime.trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) hr.le)))) hstart 0 (by simp)
  rw [F.graph_initial_zero hr,sub_zero] at hend
  exact hend.ne hv'

end FrameFamily

end Muskat.Two
