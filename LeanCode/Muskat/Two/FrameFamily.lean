module

public import Muskat.Two.FrameLaw

@[expose] public section

/-! Scale-indexed moving centers and continuity of their rescaled graphs
and flux moments, with the original relative time topology. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

/-- A common initial graph point for all positive moving-frame radii. -/
structure FrameFamily {a b : ℝ} (S : TwoFluid (Icc a b)) (t₀ : Icc a b) (x₀ : ℝ) where
  center : ℝ → ℝ → ℂ
  initial : ∀ r > 0, center r t₀ = ⟨x₀,S.f t₀ x₀⟩
  ode : ∀ r > 0, ∀ t ∈ Icc a b, HasDerivWithinAt (center r)
    (frameVelocity (equalStreamCoeff S) (S.f t) r (center r t)) (Icc a b) t

theorem existsFrameFamily {a b : ℝ} (S : TwoFluid (Icc a b)) (t₀ : Icc a b) (x₀ : ℝ) :
    Nonempty (FrameFamily S t₀ x₀) := by
  classical
  choose F hF using fun r (hr : 0 < r) =>
    movingCenter S t₀ ⟨x₀,S.f t₀ x₀⟩ (equalStreamCoeff S) hr
  let G (r : ℝ) := if hr : 0 < r then F r hr else fun _ => 0
  exact ⟨⟨G,fun r hr => by simpa [G,hr] using (hF r hr).1,
    fun r hr => by simpa [G,hr] using (hF r hr).2⟩⟩

namespace FrameFamily

variable {a b : ℝ} {S : TwoFluid (Icc a b)} {t₀ : Icc a b} {x₀ : ℝ}

def graph (F : FrameFamily S t₀ x₀) (r t x : ℝ) := scaledHeight S.f (F.center r) r t x

theorem graph_initial (F : FrameFamily S t₀ x₀) {r : ℝ} (hr : 0 < r) (x : ℝ) :
    F.graph r t₀ x = (S.f t₀ (x₀+r*x)-S.f t₀ x₀)/r := by simp [graph,scaledHeight,F.initial r hr]

theorem graph_initial_zero (F : FrameFamily S t₀ x₀) {r : ℝ} (hr : 0 < r) : F.graph r t₀ 0 = 0 := by
  simp [F.graph_initial hr]

theorem graph_lipschitz (F : FrameFamily S t₀ x₀) {t r : ℝ} (hr : 0 < r) {L : ℝ≥0}
    (hL : LipschitzWith L (S.f t)) : LipschitzWith L (F.graph r t) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [graph,scaledHeight,Real.dist_eq,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  have hh := hL.dist_le_mul ((F.center r t).re+r*x) ((F.center r t).re+r*y)
  simp only [Real.dist_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_pos hr] at hh
  exact hh.trans_eq (by ring)

theorem graph_continuous (F : FrameFamily S t₀ x₀) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : Icc a b × ℝ => F.graph r p.1 p.2) := by
  have hγ : Continuous (fun s : Icc a b => F.center r s) :=
    (show ContinuousOn (F.center r) (Icc a b) from fun s hs => (F.ode r hr s hs).continuousWithinAt).restrict
  let A (p : Icc a b × ℝ) := (F.center r p.1).re+r*p.2
  have hA : Continuous A := ((Complex.continuous_re.comp hγ).comp continuous_fst).add
    ((continuous_const (y := r)).mul continuous_snd)
  exact (((continuousHeight S).comp (continuous_fst.prodMk hA)).sub
    ((Complex.continuous_im.comp hγ).comp continuous_fst)).div_const r

theorem flux_continuous (F : FrameFamily S t₀ x₀) {r : ℝ} (hr : 0 < r) :
    Continuous (fun p : Icc a b × ℝ =>
      nonlinearTrace (equalStreamCoeff S) (F.graph r p.1) p.2) := by
  have hG := F.graph_continuous hr
  apply continuous_iff_continuousAt.mpr
  intro p
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have ht := continuous_fst.continuousAt.tendsto.comp hs
  have hx := continuous_snd.continuousAt.tendsto.comp hs
  have hg (t : Icc a b) : Continuous (F.graph r t) := hG.comp ((continuous_const (y := t)).prodMk continuous_id)
  have hl (x : ℝ) : Tendsto (fun n => F.graph r (s n).1 x) atTop (𝓝 (F.graph r p.1 x)) :=
    hG.continuousAt.tendsto.comp (ht.prodMk_nhds tendsto_const_nhds)
  have hz : Tendsto (fun n => (⟨(s n).2,F.graph r (s n).1 (s n).2⟩ : ℂ)) atTop
      (𝓝 (⟨p.2,F.graph r p.1 p.2⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
      (hx.prodMk_nhds (hG.continuousAt.tendsto.comp hs))
  have hk := renormalizedKernel (hg p.1) (fun n => hg (s n).1) hl (equalStreamCoeff S)
  have hv := (renormalizedStream_continuous (hg p.1) (equalStreamCoeff S)).continuousAt
    (x := (⟨p.2,F.graph r p.1 p.2⟩ : ℂ))
  exact hk.tendsto_comp hv hz

def moment (F : FrameFamily S t₀ x₀) (η : ℝ → ℝ) (r t : ℝ) :=
  ∫ x, η x*F.graph r t x

def momentFlux (F : FrameFamily S t₀ x₀) (η : ℝ → ℝ) (r t : ℝ) :=
  ∫ x, deriv η x*nonlinearTrace (equalStreamCoeff S) (F.graph r t) x

theorem moment_continuous (F : FrameFamily S t₀ x₀) {η : ℝ → ℝ} (hη : IsTestOn univ η)
    {r : ℝ} (hr : 0 < r) : ContinuousOn (F.moment η r) (Icc a b) :=
  continuousOn_iff_continuous_restrict.mpr (continuous_integral_test (F.graph_continuous hr) hη)

theorem momentFlux_continuous (F : FrameFamily S t₀ x₀) {η : ℝ → ℝ} (hη : IsTestOn univ η)
    {r : ℝ} (hr : 0 < r) : ContinuousOn (F.momentFlux η r) (Icc a b) :=
  continuousOn_iff_continuous_restrict.mpr (continuous_integral_test (F.flux_continuous hr) (deriv_test hη))

theorem moment_integrated (F : FrameFamily S t₀ x₀) (hab : a < b) (hμ : S.μLower = S.μUpper)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) {r s t : ℝ} (hr : 0 < r) (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    F.moment η r t - F.moment η r s = -(∫ u in s..t, F.momentFlux η r u)/r := by
  have hI : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hd (u : ℝ) (hu : u ∈ Ioo (min s t) (max s t)) :
      HasDerivAt (F.moment η r) (-(F.momentFlux η r u)/r) u := by
    have hu' : u ∈ Ioo a b :=
      ⟨(le_min hs.1 ht.1).trans_lt hu.1,hu.2.trans_le (max_le hs.2 ht.2)⟩
    exact translatedGraphLaw hab S hμ hr (F.ode r hr) hη hu'
  have hc := (F.momentFlux_continuous hη hr).mono hI
  have he := intervalIntegral.integral_eq_sub_of_hasDeriv_right ((F.moment_continuous hη hr).mono hI)
    (fun u hu => (hd u hu).hasDerivWithinAt) (hc.neg.div_const r |>.intervalIntegrable)
  simpa only [intervalIntegral.integral_div,intervalIntegral.integral_neg] using he.symm

end FrameFamily

end Muskat.Two
