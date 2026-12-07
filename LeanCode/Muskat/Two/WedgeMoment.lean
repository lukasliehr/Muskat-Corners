module

public import Muskat.Two.FrameModulus
public import Muskat.Two.WedgeTest

@[expose] public section

/-! The two-parameter flux limit in the moving frame. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

theorem trace_moment_tendsto {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {L : ℝ≥0}
    (hg : Continuous g) (hf : ∀ n, LipschitzWith L (f n))
    (hl : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (c : ℝ) {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    Tendsto (fun n => ∫ x, η x*nonlinearTrace c (f n) x) atTop (𝓝 (∫ x, η x*nonlinearTrace c g x)) := by
  obtain ⟨A,hA,hAB⟩ := hη.2.1.isBounded.exists_pos_norm_lt
  let B := A + (|g 0|+1+(L:ℝ)*A)
  obtain ⟨C,hC⟩ := renormalizedStream_bounded (isCompact_closedBall (0:ℂ) B) c
  have hi := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖η x‖ * |C|)
    (.of_forall fun n => (hη.1.continuous.mul (nonlinearTrace_continuous (hf n).continuous c)).aestronglyMeasurable)
    ?_ (hi.norm.mul_const _) ?_
  · filter_upwards [(hl 0).norm.eventually_lt_const (show ‖g 0‖ < |g 0|+1 by rw [Real.norm_eq_abs]; linarith)] with n hn
    apply Eventually.of_forall
    intro x
    by_cases hx : η x = 0
    · simp [hx]
    · have h₁ := hAB _ (subset_tsupport _ hx)
      have hd := (hf n).dist_le_mul x 0
      simp only [Real.dist_eq,sub_zero] at hd
      have hh : |f n x| ≤ |g 0|+1+(L:ℝ)*A := by
        have h := abs_sub (f n x-f n 0) (-f n 0)
        simp only [sub_neg_eq_add,sub_add_cancel,abs_neg] at h
        rw [Real.norm_eq_abs] at hn
        have hd' := hd.trans (mul_le_mul_of_nonneg_left h₁.le L.2)
        linarith
      have hb : (⟨x,f n x⟩ : ℂ) ∈ Metric.closedBall 0 B := by
        rw [Metric.mem_closedBall,dist_zero_right]
        exact (Complex.norm_le_abs_re_add_abs_im _).trans (add_le_add h₁.le hh)
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC _ hb _ (hf n).continuous).trans (le_abs_self _)) (norm_nonneg _)
  · apply Eventually.of_forall
    intro x
    have hz : Tendsto (fun n => (⟨x,f n x⟩ : ℂ)) atTop (𝓝 (⟨x,g x⟩ : ℂ)) :=
      Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp (tendsto_const_nhds.prodMk_nhds (hl x))
    exact ((renormalizedKernel hg (fun n => (hf n).continuous) hl c).tendsto_comp
      (renormalizedStream_continuous hg c).continuousAt hz).const_mul _

namespace FrameFamily

variable {a b : ℝ} {S : TwoFluid (Icc a b)} {t₀ : Icc a b} {x₀ : ℝ}

def WedgeAt (F : FrameFamily S t₀ x₀) (p q : ℝ) := ∀ B > 0, TendstoUniformlyOn
  (fun r => F.graph r t₀) (wedge p q) (𝓝[>] 0) (Icc (-B) B)

theorem exists_wedgeAt (F : FrameFamily S t₀ x₀) (hc : IsCorner (S.f t₀) x₀) :
    ∃ p q, p ≠ q ∧ F.WedgeAt p q := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨p,q,hpq,hh⟩ := corner_wedge_blowup (hL _ t₀.2) hc
  refine ⟨p,q,hpq,?_⟩
  intro B hB
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (hh B hB) ε he,self_mem_nhdsWithin] with r hr hp
  intro x hx
  simpa only [F.graph_initial (show 0 < r from hp)] using hr x hx

theorem WedgeAt.initial_at {F : FrameFamily S t₀ x₀} {p q : ℝ} (h : F.WedgeAt p q) (x : ℝ) :
    Tendsto (fun r => F.graph r t₀ x) (𝓝[>] 0) (𝓝 (wedge p q x)) :=
  (h (|x|+1) (by positivity)).tendsto_at (abs_le.mp (by linarith : |x| ≤ |x|+1))

theorem WedgeAt.varying_time {F : FrameFamily S t₀ x₀} {p q : ℝ} (hw : F.WedgeAt p q)
    (hab : a < b) (hμ : S.μLower = S.μUpper) {r t : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (htr : Tendsto r atTop (𝓝[>] 0)) (ht : ∀ n, t n ∈ Icc a b)
    (hs : Tendsto (fun n => |t n-t₀|/r n) atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => F.graph (r n) (t n) x) atTop (𝓝 (wedge p q x)) := by
  have hx := (hw.initial_at x).comp htr
  have hd : Tendsto (fun n => F.graph (r n) (t n) x-F.graph (r n) t₀ x) atTop (𝓝 0) := by
    apply NormedAddGroup.tendsto_nhds_zero.mpr
    intro ε he
    obtain ⟨σ,hσ,h⟩ := F.frameModulus hab hμ (B := |x|) (abs_nonneg _) he
    filter_upwards [hs.eventually_lt_const hσ] with n hn
    exact h (hr n) (ht n) ((div_lt_iff₀ (hr n)).mp hn).le x le_rfl
  simpa only [zero_add,Function.comp_def,sub_add_cancel] using hd.add hx

/-- All fluxes at intermediate times converge jointly to the wedge flux.
The tolerance is fixed before either the small time or the spatial radius. -/
theorem wedgeMoment (F : FrameFamily S t₀ x₀) {p q : ℝ} (hw : F.WedgeAt p q)
    (hab : a < b) (hμ : S.μLower = S.μUpper) {η : ℝ → ℝ} (hη : IsTestOn univ η)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ r ∈ Ioc 0 δ, ∀ t ∈ Icc a b, |t-t₀| ≤ δ*r →
      |F.momentFlux η r t - (∫ x, deriv η x*nonlinearTrace (equalStreamCoeff S) (wedge p q) x)| < ε := by
  by_contra! h
  let δ (n : ℕ) : ℝ := 1/(n+1 : ℝ)
  have hδ (n) : 0 < δ n := by dsimp [δ]; positivity
  have hlim : Tendsto δ atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  choose r hr t ht htime haway using fun n => h (δ n) (hδ n)
  have hrl : Tendsto r atTop (𝓝[>] 0) := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (squeeze_zero' (.of_forall fun n => (hr n).1.le) (.of_forall fun n => (hr n).2) hlim)
    (.of_forall fun n => (hr n).1)
  have hs : Tendsto (fun n => |t n-t₀|/r n) atTop (𝓝 0) :=
    squeeze_zero' (.of_forall fun n => div_nonneg (abs_nonneg _) (hr n).1.le)
      (.of_forall fun n => (div_le_iff₀ (hr n).1).mpr (htime n)) hlim
  obtain ⟨L,hL⟩ := S.lipschitz
  have hh := trace_moment_tendsto (wedge_continuous p q)
    (fun n => F.graph_lipschitz (hr n).1 (hL _ (ht n)))
    (hw.varying_time hab hμ (fun n => (hr n).1) hrl ht hs) (equalStreamCoeff S) (deriv_test hη)
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp hh ε hε).exists
  exact (haway n).not_gt hn

/-- Initial moments converge to the moments of the exact cone. -/
theorem WedgeAt.initial_moment {F : FrameFamily S t₀ x₀} {p q : ℝ} (hw : F.WedgeAt p q)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    Tendsto (F.moment η · t₀) (𝓝[>] 0) (𝓝 (∫ x, η x*wedge p q x)) := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨A,hA,hAB⟩ := hη.2.1.isBounded.exists_pos_norm_lt
  have hi := hη.1.continuous.integrable_of_hasCompactSupport (μ := volume) hη.2.1
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖η x‖*((L:ℝ)*A))
    _ _ (hi.norm.mul_const _) (.of_forall fun x => (hw.initial_at x).const_mul _)
  · filter_upwards [self_mem_nhdsWithin] with r hr
    exact (hη.1.continuous.mul (F.graph_lipschitz hr (hL _ t₀.2)).continuous).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with r hr
    apply Eventually.of_forall
    intro x
    by_cases hh : η x = 0
    · simp [hh]
    have h := (F.graph_lipschitz hr (hL _ t₀.2)).dist_le_mul x 0
    simp only [F.graph_initial_zero hr,dist_zero_right] at h
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left (hAB _ (subset_tsupport _ hh)).le L.2)) (norm_nonneg _)

end FrameFamily

end Muskat.Two
