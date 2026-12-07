module

public import Muskat.One.Curvature

@[expose] public section

/-! # The released hodograph through the free boundary -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The holomorphic interior coordinate extends through a released point, agrees
on the closed fluid near that point, and has derivative prescribed by the slope. -/
theorem freeHodograph_extension (S : OneFluid) {t x : ℝ} (ht : 0 < t)
    (hgap : S.f 0 x < S.f t x) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J (apex (S.f t) x) ∧
      (∀ᶠ z in 𝓝 (apex (S.f t) x), z.im ≤ S.f t z.re → J z = freeHodograph S t z) ∧
      deriv J (apex (S.f t) x) = (1 + ((deriv (S.f t) x : ℝ) : ℂ) * Complex.I)⁻¹ := by
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  let g := S.f t
  let c := apex g x
  have hg : LipschitzWith L g := graph_lipschitz S hL ht.le
  have hb : ∀ y, |g y| ≤ H+t := height_abs_bound S hH ht.le
  obtain ⟨F, hF₀, hbij, hFa, _, _, hgraph, _⟩ := exists_normalized_pressure_chart hg hb (S.pressure t ht.le) x
  obtain ⟨hgA,R,P,G,hR,hP,hG,hdP,_,hPe,hGe⟩ :=
    released_reflections_of_parameter S ht hgap (a := 0) (by simpa using hF₀) hFa
      F.continuous.continuousOn hbij.mapsTo hgraph
  have hP₀ : P 0 = c := by simpa using (hPe (show (0 : ℂ) ∈ ball (0 : ℂ) R ∩ {z | z.im ≤ 0} by simp [hR])).trans hF₀
  have hP' : AnalyticAt ℂ P 0 := hP _ (by simpa using mem_ball_self (x := (0 : ℂ)) hR)
  have hdP' : deriv P 0 ≠ 0 := by simpa using hdP
  let K := hP'.hasStrictDerivAt.localInverse P (deriv P 0) 0 hdP'
  have hK : AnalyticAt ℂ K c := hP₀ ▸ hP'.analyticAt_localInverse hdP'
  have hleft : ∀ᶠ w in 𝓝 (0 : ℂ), K (P w) = w := hP'.hasStrictDerivAt.eventually_left_inverse hdP'
  have hK₀ : K c = 0 := hP₀ ▸ hleft.self_of_nhds
  let J := G ∘ K
  have hJ : AnalyticAt ℂ J c := by
    apply AnalyticAt.comp _ hK
    apply hG
    simpa [hK₀] using (mem_ball_self (x := (0 : ℂ)) hR)
  let D := {w : ℂ | w.im < 0}
  have hcl : F '' closure D = closure (below g) := by rw [F.image_closure,hbij.image_eq]
  have hinv : ∀ w ∈ closure (below g), (F.symm w).im ≤ 0 := by
    intro w hw
    obtain ⟨q,hq,rfl⟩ := hcl ▸ hw
    rw [F.symm_apply_apply]
    exact (isClosed_le Complex.continuous_im continuous_const).closure_subset_iff.mpr
      (show D ⊆ {w : ℂ | w.im ≤ 0} from fun w (h : w.im < 0) => (show w.im ≤ 0 from h.le)) hq
  have hlim : Tendsto F.symm (𝓝 c) (𝓝 0) := by
    have H := F.symm.continuous.continuousAt (x := c)
    simpa [c,← hF₀] using H.tendsto
  have he : ∀ᶠ w in 𝓝 c, w.im ≤ g w.re → J w = freeHodograph S t w := by
    filter_upwards [hlim hleft, hlim (ball_mem_nhds _ hR)] with w hkw hw hy
    have hwi := hinv w (closure_below hg.continuous ▸ hy)
    have hw' : F.symm w ∈ ball ((0 : ℝ) : ℂ) R ∩ {z | z.im ≤ 0} := ⟨by simpa using hw,hwi⟩
    change K (P (F.symm w)) = F.symm w at hkw
    rw [hPe hw', F.apply_symm_apply] at hkw
    change G (K w) = freeHodograph S t w
    rw [hkw,hGe hw',Function.comp_apply,F.apply_symm_apply]
  refine ⟨J,hJ,he,?_⟩
  let m := deriv g x
  have hγ : HasDerivAt (apex g) (1+(m : ℂ)*Complex.I) x := by
    have H := Complex.ofRealCLM.hasDerivAt.add (hgA.differentiableAt.hasDerivAt.ofReal_comp.mul_const Complex.I)
    exact H.congr_of_eventuallyEq (Eventually.of_forall (fun y => Complex.mk_eq_add_mul_I _ _))
  have hγlim : Tendsto (apex g) (𝓝 x) (𝓝 c) := hγ.continuousAt.tendsto
  have hJE : (fun y : ℝ => (y : ℂ)) =ᶠ[𝓝 x] J ∘ apex g := by
    filter_upwards [hγlim he] with y hy
    exact (hy le_rfl |>.trans (freeHodograph_on_top S ht y)).symm
  have dJ := (hJ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt x hγ
  have H := (dJ.congr_of_eventuallyEq hJE).unique (Complex.ofRealCLM.hasDerivAt (x := x))
  change (1+(m : ℂ)*Complex.I) * deriv J c = 1 at H
  apply eq_inv_of_mul_eq_one_left
  rw [mul_comm]
  exact H

/-- The real derivative continued from below to the explicitly known graph trace. -/
def freeHodographDensity (S : OneFluid) (t : ℝ) (z : ℂ) : ℝ :=
  if z.im < S.f t z.re then (deriv (freeHodograph S t) z).re else (1 + (deriv (S.f t) z.re)^2)⁻¹

theorem freeHodographDensity_continuousAt (S : OneFluid) {t : ℝ} (ht : 0 < t)
    {z : ℂ} (h : S.f 0 z.re < z.im) (hz : z.im ≤ S.f t z.re) :
    ContinuousAt (freeHodographDensity S t) z := by
  have O := pressure_domain_isOpen (S.pressure t ht.le)
  rcases hz.lt_or_eq with hz | hz
  · apply (Complex.continuous_re.continuousAt.comp (freeHodograph_analytic S ht z ⟨h,hz⟩).deriv.continuousAt).congr_of_eventuallyEq
    filter_upwards [O.mem_nhds hz] with w hw using if_pos (show w.im < S.f t w.re from hw)
  let x := z.re
  have he : z = apex (S.f t) x := Complex.ext rfl hz
  have hgap : S.f 0 x < S.f t x := h.trans_eq hz
  obtain ⟨J,hJ,hE,hd⟩ := freeHodograph_extension S ht hgap
  rw [← he] at hJ hE hd
  let k := (1+(deriv (S.f t) x)^2)⁻¹
  have hden : 0 < 1+(deriv (S.f t) x)^2 := by positivity
  have hD : (deriv J z).re = k := by
    rw [hd,Complex.inv_re]
    simp [k,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,pow_two,div_eq_mul_inv]
  have t₁ : Tendsto (fun w => (deriv J w).re) (𝓝 z) (𝓝 k) :=
    hD ▸ Complex.continuous_re.continuousAt.comp hJ.deriv.continuousAt
  have t₂ : Tendsto (fun w : ℂ => (1+(deriv (S.f t) w.re)^2)⁻¹) (𝓝 z) (𝓝 k) :=
    by
      change ContinuousAt (fun w : ℂ => (1+(deriv (S.f t) w.re)^2)⁻¹) z
      have hx : AnalyticAt ℝ (deriv (S.f t)) x := (released_analytic S ht hgap).deriv
      have hh : ContinuousAt (fun w : ℂ => deriv (S.f t) w.re) z :=
        ContinuousAt.comp' (g := deriv (S.f t)) (f := Complex.re) hx.continuousAt (Complex.continuous_re.continuousAt (x := z))
      fun_prop (disch := exact hden.ne')
  have hval : freeHodographDensity S t z = k := if_neg hz.not_lt
  rw [ContinuousAt, hval]
  apply (t₁.if' (p := fun w : ℂ => w.im < S.f t w.re) t₂).congr'
  filter_upwards [hE.eventually_nhds] with w hw
  by_cases hf : w.im < S.f t w.re
  · have heq : J =ᶠ[𝓝 w] freeHodograph S t := by
      filter_upwards [hw, O.mem_nhds hf] with v hv hv' using hv (le_of_lt (show v.im < S.f t v.re from hv'))
    simp [freeHodographDensity, hf,heq.deriv_eq]
  · simp [freeHodographDensity,hf]

theorem freeHodographDensity_harmonic (S : OneFluid) {t : ℝ} (ht : 0 < t) :
    HarmonicOnNhd (freeHodographDensity S t) (sweptStrip S t) := by
  intro z hz
  have O := pressure_domain_isOpen (S.pressure t ht.le)
  apply (harmonicAt_congr_nhds (f₂ := fun w => (deriv (freeHodograph S t) w).re) _).mpr
    (freeHodograph_analytic S ht _ hz).deriv.harmonicAt_re
  filter_upwards [O.mem_nhds hz.2] with w hw using if_pos (show w.im < S.f t w.re from hw)

theorem freeHodographDensity_on_top (S : OneFluid) {t : ℝ} {L : ℝ≥0} (ht : 0 ≤ t)
    (hL : LipschitzWith L (S.f 0)) (x : ℝ) :
    (1+(L : ℝ)^2)⁻¹ ≤ freeHodographDensity S t (apex (S.f t) x) := by
  have hl := norm_deriv_le_of_lipschitz (x₀ := x) (graph_lipschitz S hL ht)
  change (1+(L : ℝ)^2)⁻¹ ≤ (if S.f t x < S.f t x then _ else (1+(deriv (S.f t) x)^2)⁻¹)
  rw [if_neg (lt_irrefl _)]
  apply inv_anti₀ (by positivity)
  apply add_le_add_right
  apply sq_le_sq.mpr
  simpa using hl

end Muskat.Proof
