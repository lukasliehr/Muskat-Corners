module

public import Muskat.Analysis.SchwarzReflection
public import Muskat.Analysis.BoundaryDerivative
public import Muskat.One.ReleasedGraph

@[expose] public section

/-! # Analyticity of the free graph from a boundary parametrization -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Complex
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- A complex parameter for the physical graph and a holomorphic coordinate with
real boundary value `Re F` give a real-analytic graph. Both are reflected through
the diameter. Strict negativity on the lower side rules out a vanishing derivative
of the real boundary parameter. -/
theorem reflect_graph_parameter {F H : ℂ → ℂ} {g : ℝ → ℝ} {a R : ℝ} (hR : 0 < R)
    (hFa : AnalyticOnNhd ℂ F (ball (a : ℂ) R ∩ {z | z.im < 0}))
    (hFc : ContinuousOn F (ball (a : ℂ) R ∩ {z | z.im ≤ 0}))
    (hHa : AnalyticOnNhd ℂ H (ball (a : ℂ) R ∩ {z | z.im < 0}))
    (hHc : ContinuousOn H (ball (a : ℂ) R ∩ {z | z.im ≤ 0}))
    (hneg : ∀ z ∈ ball (a : ℂ) R, z.im < 0 → (H z).im < 0)
    (htrace : ∀ z ∈ ball (a : ℂ) R, z.im = 0 → H z = ((F z).re : ℂ) ∧ (F z).im = g (F z).re) :
    AnalyticAt ℝ g (F a).re ∧ ∃ P G : ℂ → ℂ,
      AnalyticOnNhd ℂ P (ball (a : ℂ) R) ∧ AnalyticOnNhd ℂ G (ball (a : ℂ) R) ∧
      deriv P a ≠ 0 ∧ deriv G a ≠ 0 ∧ EqOn P F (ball (a : ℂ) R ∩ {z | z.im ≤ 0}) ∧
      EqOn G H (ball (a : ℂ) R ∩ {z | z.im ≤ 0}) := by
  let B := ball (a : ℂ) R
  have hre : ∀ z ∈ B, z.im = 0 → (H z).im = 0 := by
    intro z hz h
    rw [(htrace z hz h).1, ofReal_im]
  obtain ⟨G, hG, hGe⟩ := schwarz_reflect_real hHa hHc hre
  let Q := fun z => I * (F z - G z)
  have qre : ∀ z ∈ B, z.im = 0 → (Q z).im = 0 := by
    intro z hz h
    have H := (hGe ⟨hz,h.le⟩).trans (htrace z hz h).1
    simp [Q,H,mul_im]
  have qA : AnalyticOnNhd ℂ Q (B ∩ {z | z.im < 0}) := fun z hz =>
    analyticAt_const.mul ((hFa z hz).sub (hG z hz.1))
  have qC : ContinuousOn Q (B ∩ {z | z.im ≤ 0}) := continuousOn_const.mul
    (hFc.sub (hG.continuousOn.mono inter_subset_left))
  obtain ⟨K, hK, hKe⟩ := schwarz_reflect_real qA qC qre
  let P := fun z => G z - I * K z
  have hP : AnalyticOnNhd ℂ P B := fun z hz => (hG z hz).sub (analyticAt_const.mul (hK z hz))
  have hPe : EqOn P F (B ∩ {z | z.im ≤ 0}) := by
    intro z hz
    change G z - I * K z = F z
    rw [hKe hz]
    dsimp [Q]
    rw [← mul_assoc, I_mul_I]
    ring
  have hdG := deriv_ne_zero_of_halfdisk hR hG (fun z hz h => by rw [hGe ⟨hz,h.le⟩]; exact hneg _ hz h)
    (fun z hz h => by rw [hGe ⟨hz,h.le⟩]; exact hre _ hz h)
  let X := fun y : ℝ => (G y).re
  let Y := fun y : ℝ => (P y).im
  have hGa := hG _ (mem_ball_self hR)
  have hPa := hP _ (mem_ball_self hR)
  have hX : AnalyticAt ℝ X a := Complex.reCLM.analyticAt _ |>.comp
    (hGa.restrictScalars.comp (Complex.ofRealCLM.analyticAt a))
  have hY : AnalyticAt ℝ Y a := Complex.imCLM.analyticAt _ |>.comp
    (hPa.restrictScalars.comp (Complex.ofRealCLM.analyticAt a))
  have hnear : ∀ᶠ y : ℝ in 𝓝 a, (y : ℂ) ∈ B := Complex.continuous_ofReal.continuousAt
    (ball_mem_nhds _ hR)
  have he (y : ℝ) (hy : (y : ℂ) ∈ B) : G y = ↑(F y).re :=
    (hGe ⟨hy,by simp⟩).trans (htrace _ hy rfl).1
  have hreal : (fun y : ℝ => (G y : ℂ)) =ᶠ[𝓝 a] (fun y => (X y : ℂ)) := by
    filter_upwards [hnear] with y hy
    simp [X,he y hy]
  have dG := hGa.differentiableAt.hasDerivAt
  have hder := dG.real_of_complex
  have hder' := (hder.ofReal_comp.congr_of_eventuallyEq hreal).unique dG.comp_ofReal
  have hdX : deriv X a ≠ 0 := by
    rw [show deriv X a = _ from hder.deriv]
    exact fun h => hdG (hder'.symm.trans (by simp [h]))
  have hEq : Y =ᶠ[𝓝 a] g ∘ X := by
    filter_upwards [hnear] with y hy
    change (P y).im = g (G y).re
    rw [hPe ⟨hy,by simp⟩, he y hy, ofReal_re]
    exact (htrace _ hy rfl).2
  have H := (analyticAt_comp_iff_of_deriv_ne_zero hX hdX).mp (hY.congr hEq)
  have hline : X =ᶠ[𝓝 a] (fun y : ℝ => (P y).re) := by
    filter_upwards [hnear] with y hy
    simp [X,he y hy,hPe ⟨hy,by simp⟩]
  have heder := hPa.differentiableAt.hasDerivAt.real_of_complex.congr_of_eventuallyEq hline
  have hdP : deriv P a ≠ 0 := fun hzero => hdX (heder.deriv.trans (by simp [hzero]))
  refine ⟨?_,P,G,hP,hG,hdP,hdG,hPe,hGe⟩
  simpa [X, he a (mem_ball_self hR)] using H

theorem analytic_graph_of_parameter {F H : ℂ → ℂ} {g : ℝ → ℝ} {a R : ℝ} (hR : 0 < R)
    (hFa : AnalyticOnNhd ℂ F (ball (a : ℂ) R ∩ {z | z.im < 0}))
    (hFc : ContinuousOn F (ball (a : ℂ) R ∩ {z | z.im ≤ 0}))
    (hHa : AnalyticOnNhd ℂ H (ball (a : ℂ) R ∩ {z | z.im < 0}))
    (hHc : ContinuousOn H (ball (a : ℂ) R ∩ {z | z.im ≤ 0}))
    (hneg : ∀ z ∈ ball (a : ℂ) R, z.im < 0 → (H z).im < 0)
    (htrace : ∀ z ∈ ball (a : ℂ) R, z.im = 0 → H z = ((F z).re : ℂ) ∧ (F z).im = g (F z).re) :
    AnalyticAt ℝ g (F a).re  :=
  (reflect_graph_parameter hR hFa hFc hHa hHc hneg htrace).1

/-- A boundary-extended conformal parameter at a released point suffices to
reflect the obstacle hodograph and recover the physical graph. -/
theorem released_reflections_of_parameter (S : OneFluid) {t x : ℝ} (ht : 0 < t)
    (hgap : S.f 0 x < S.f t x) {F : ℂ → ℂ} {a : ℝ} (hFa : F a = apex (S.f t) x)
    (hh : AnalyticOnNhd ℂ F {z | z.im < 0}) (hc : ContinuousOn F {z | z.im ≤ 0})
    (hmap : MapsTo F {z | z.im < 0} (below (S.f t)))
    (hfr : ∀ r : ℝ, (F r).im = S.f t (F r).re) :
    AnalyticAt ℝ (S.f t) x ∧ ∃ (R : ℝ) (P G : ℂ → ℂ), 0 < R ∧
      AnalyticOnNhd ℂ P (ball (a : ℂ) R) ∧ AnalyticOnNhd ℂ G (ball (a : ℂ) R) ∧
      deriv P a ≠ 0 ∧ deriv G a ≠ 0 ∧ EqOn P F (ball (a : ℂ) R ∩ {z | z.im ≤ 0}) ∧
      EqOn G (freeHodograph S t ∘ F) (ball (a : ℂ) R ∩ {z | z.im ≤ 0}) := by
  let above := {z : ℂ | S.f 0 z.re < z.im}
  obtain ⟨L,hL⟩ := S.lipschitz
  have O : IsOpen above := isOpen_lt (hL.continuous.comp Complex.continuous_re) Complex.continuous_im
  have hi : F a ∈ above := hFa ▸ hgap
  have hN := hc (a : ℂ) (by simp) (O.mem_nhds hi)
  obtain ⟨V,hV,ha,hsub⟩ := mem_nhdsWithin.mp hN
  obtain ⟨R,hR,hB⟩ := Metric.isOpen_iff.mp hV (a : ℂ) ha
  let B := ball (a : ℂ) R
  have hstrip (w : ℂ) (hw : w ∈ B) (hy : w.im < 0) : F w ∈ sweptStrip S t :=
    ⟨hsub ⟨hB hw,hy.le⟩, hmap hy⟩
  have trace (w : ℂ) (hw : w.im = 0) : (F w).im = S.f t (F w).re := by
    have e : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hw]
    simpa [e] using hfr w.re
  have HA : AnalyticOnNhd ℂ (freeHodograph S t ∘ F) (B ∩ {z | z.im < 0}) := fun w hw =>
    (freeHodograph_analytic S ht _ (hstrip w hw.1 hw.2)).comp (hh w hw.2)
  have H := reflect_graph_parameter (g := S.f t) hR (hh.mono inter_subset_right)
    (hc.mono inter_subset_right) HA ((freeHodograph_continuous S ht).comp_continuousOn (hc.mono inter_subset_right))
    (fun w hw hy => freeHodograph_im_neg S ht (hstrip w hw hy)) (fun w _ hw => by
      refine ⟨?_, trace w hw⟩
      have he : F w = apex (S.f t) (F w).re := Complex.ext rfl (trace w hw)
      exact (congrArg (freeHodograph S t) he).trans (freeHodograph_on_top S ht _))
  obtain ⟨hr,P,G,ha⟩ := H
  exact ⟨by simpa [hFa,apex] using hr, R,P,G,hR,ha⟩

theorem released_analytic_of_parameter (S : OneFluid) {t x : ℝ} (ht : 0 < t)
    (hgap : S.f 0 x < S.f t x) {F : ℂ → ℂ} {a : ℝ} (hFa : F a = apex (S.f t) x)
    (hh : AnalyticOnNhd ℂ F {z | z.im < 0}) (hc : ContinuousOn F {z | z.im ≤ 0})
    (hmap : MapsTo F {z | z.im < 0} (below (S.f t)))
    (hfr : ∀ r : ℝ, (F r).im = S.f t (F r).re) : AnalyticAt ℝ (S.f t) x  :=
  (released_reflections_of_parameter S ht hgap hFa hh hc hmap hfr).1

end Muskat.Proof
