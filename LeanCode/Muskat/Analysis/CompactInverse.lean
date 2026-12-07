module

public import Muskat.Analysis.UniqueFiber

@[expose] public section

/-! # Inverting an analytic coordinate over a compact source -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace Muskat.Proof

/-- The locally injective neighborhoods furnished by the holomorphic inverse theorem. -/
theorem analytic_injOn_nhds {f : ℂ → ℂ} {z : ℂ} (ha : AnalyticAt ℂ f z) (hd : deriv f z ≠ 0) :
    ∃ V ∈ 𝓝 z, InjOn f V := by
  let K := ha.hasStrictDerivAt.localInverse f (deriv f z) z hd
  have h : ∀ᶠ y in 𝓝 z, K (f y) = y := ha.hasStrictDerivAt.eventually_left_inverse hd
  exact ⟨{y | K (f y) = y}, h, fun y hy w hw he => hy.symm.trans ((congrArg K he).trans hw)⟩

/-- A compact source with unique boundary fibers yields a continuous inverse on
the boundary as well. On the open target the nonzero analytic derivative makes
that inverse holomorphic. -/
theorem analytic_compact_inverse {f : ℂ → ℂ} {K U B : Set ℂ} (hK : IsCompact K)
    (hc : ContinuousOn f K) (hU : IsOpen U) (hconn : IsPreconnected U) (hUB : U ⊆ B)
    (hreg : ∀ z ∈ K, f z ∈ U → z ∈ interior K ∧ AnalyticAt ℂ f z ∧ deriv f z ≠ 0)
    (hseed : ∃ w ∈ U, ∃! z, z ∈ K ∧ f z = w)
    (hb : ∀ w ∈ B \ U, ∃! z, z ∈ K ∧ f z = w) :
    ∃ F : ℂ → ℂ, ContinuousOn F B ∧ AnalyticOnNhd ℂ F U ∧ ∀ w ∈ B, F w ∈ K ∧ f (F w) = w := by
  classical
  have hi := singleton_fibers_of_compact hK hc hU hconn (f := f)
    (fun z hz hfz V hV => by
      obtain ⟨hin,hd,hne⟩ := hreg z hz hfz
      rw [← hd.hasStrictDerivAt.map_nhds_eq hne]
      apply Filter.image_mem_map
      exact inter_mem hV (mem_interior_iff_mem_nhds.mp hin))
    (fun z hz hfz => by
      obtain ⟨V,hV,hinj⟩ := analytic_injOn_nhds (hreg z hz hfz).2.1 (hreg z hz hfz).2.2
      exact ⟨V,hV,hinj.mono inter_subset_left⟩) hseed
  have huniq (w : ℂ) (hw : w ∈ B) : ∃! z, z ∈ K ∧ f z = w := by
    by_cases h : w ∈ U
    · exact hi w h
    · exact hb w ⟨hw,h⟩
  let F (w : ℂ) := if h : w ∈ B then (huniq w h).exists.choose else 0
  have spec (w : ℂ) (hw : w ∈ B) : F w ∈ K ∧ f (F w) = w := by
    simpa [F, hw] using (huniq w hw).exists.choose_spec
  have cf : ContinuousOn F B := by
    intro w hw
    apply _root_.tendsto_nhds.mpr
    intro V hV hFw
    have H := ((hK.diff hV).image_of_continuousOn (hc.mono sdiff_subset)).isClosed
    have hn : w ∉ f '' (K \ V) := by
      rintro ⟨z,hz,hzw⟩
      have hzF := (huniq w hw).unique ⟨hz.1,hzw⟩ (spec w hw)
      exact hz.2 (hzF ▸ hFw)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (H.isOpen_compl.mem_nhds hn)] with w' hw' hfar
    by_contra hn'
    exact hfar ⟨F w',⟨(spec w' hw').1,hn'⟩,(spec w' hw').2⟩
  refine ⟨F, cf, ?_, spec⟩
  intro w hw
  obtain ⟨hz,he⟩ := spec w (hUB hw)
  obtain ⟨hzi,ha,hd⟩ := hreg (F w) hz (by rwa [he])
  let G := ha.hasStrictDerivAt.localInverse f (deriv f (F w)) (F w) hd
  have hG : AnalyticAt ℂ G w := he ▸ ha.analyticAt_localInverse hd
  have h₀ : G w = F w := (congrArg G he).symm.trans (ha.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have htend : Tendsto G (𝓝 w) (𝓝 (F w)) := h₀ ▸ hG.continuousAt.tendsto
  apply hG.congr
  have hright : ∀ᶠ v in 𝓝 w, f (G v) = v := he ▸ ha.hasStrictDerivAt.eventually_right_inverse hd
  filter_upwards [htend (mem_interior_iff_mem_nhds.mp hzi),hright, hU.mem_nhds hw] with v hv hgg hvU
  exact (huniq _ (hUB hvU)).unique ⟨hv,hgg⟩ (spec _ (hUB hvU))

end Muskat.Proof
