module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! Compact tests, weak Laplacians and the planar measure of a graph. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal ContDiff Topology Distributions Laplacian

namespace Muskat.Proof

theorem bundleTests {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {φ : E → ℝ} :
    IsTestOn U φ ↔ ∃ ψ : 𝓓(⟨U, hU⟩, ℝ), (ψ : E → ℝ) = φ := by
  constructor
  · rintro ⟨hs, hc, hsub⟩
    exact ⟨⟨φ, hs, hc, hsub⟩, rfl⟩
  · rintro ⟨ψ, rfl⟩
    exact ⟨ψ.contDiff, ψ.hasCompactSupport, ψ.tsupport_subset⟩

theorem testOn_mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U V : Set E} {φ : E → ℝ} (h : IsTestOn U φ) (hUV : U ⊆ V) : IsTestOn V φ :=
  ⟨h.1, h.2.1, h.2.2.trans hUV⟩

/-- Distributional equality on compactly supported smooth tests. -/
def WeakLap (U : Set ℂ) (u g : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, IsTestOn U φ → (∫ z in U, u z * (Δ φ) z) = ∫ z in U, g z * φ z

/-- Distributional subharmonicity on nonnegative smooth tests. -/
def WeakSubharmonic (U : Set ℂ) (u : ℂ → ℝ) : Prop :=
  ∀ φ : ℂ → ℝ, IsTestOn U φ → (∀ z, 0 ≤ φ z) → 0 ≤ ∫ z in U, u z * (Δ φ) z

theorem weakLap_indicator_iff {U A : Set ℂ} (hA : MeasurableSet A) (u : ℂ → ℝ) :
    WeakLap U u (A.indicator (fun _ => 1)) ↔ HasIndicatorLaplacian u A U := by
  have heq (φ : ℂ → ℝ) :
      (∫ z in U, A.indicator (fun _ => (1 : ℝ)) z * φ z) = ∫ z in U ∩ A, φ z := by
    calc
      _ = ∫ z in U, A.indicator φ z := by
        congr 1
        funext z
        by_cases h : z ∈ A <;> simp [h]
      _ = _ := by rw [integral_indicator hA, Measure.restrict_restrict hA, inter_comm]
  unfold WeakLap HasIndicatorLaplacian
  simp only [heq]

theorem WeakLap.subharmonic {U : Set ℂ} {u g : ℂ → ℝ}
    (h : WeakLap U u g) (hg : 0 ≤ᵐ[volume.restrict U] g) : WeakSubharmonic U u := by
  intro φ hφ hn
  rw [h φ hφ]
  apply integral_nonneg_of_ae
  filter_upwards [hg] with x hx using mul_nonneg hx (hn x)

theorem isOpen_below {g : ℝ → ℝ} (hg : Continuous g) : IsOpen (below g) :=
  isOpen_lt Complex.continuous_im (hg.comp Complex.continuous_re)

theorem closure_below {g : ℝ → ℝ} (hg : Continuous g) :
    closure (below g) = {z | z.im ≤ g z.re} := by
  apply Subset.antisymm
  · exact closure_minimal (fun z (h : z.im < g z.re) => (show z.im ≤ g z.re from h.le))
      (isClosed_le Complex.continuous_im (hg.comp Complex.continuous_re))
  · intro z hz
    let l : ℝ → ℂ := fun y => ⟨z.re, y⟩
    have hl : Continuous l :=
      Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hy : z.im ∈ closure (Iio (g z.re)) := by rwa [closure_Iio]
    have hi : l '' Iio (g z.re) ⊆ below g := by rintro _ ⟨y, hy, rfl⟩; exact hy
    exact closure_mono hi (mem_closure_image hl.continuousAt hy)

theorem frontier_below {g : ℝ → ℝ} (hg : Continuous g) :
    frontier (below g) = {z | z.im = g z.re} := by
  rw [(isOpen_below hg).frontier_eq, closure_below hg]
  ext z
  change (z.im ≤ g z.re ∧ ¬ z.im < g z.re) ↔ _
  exact ⟨fun h => le_antisymm h.1 (le_of_not_gt h.2), fun h => ⟨h.le, h.not_lt⟩⟩

theorem volume_graph_zero {g : ℝ → ℝ} (hg : Measurable g) :
    volume {z : ℂ | z.im = g z.re} = 0 := by
  let G := {xy : ℝ × ℝ | xy.2 = g xy.1}
  have hG : MeasurableSet G := measurableSet_eq_fun measurable_snd (hg.comp measurable_fst)
  change volume (Complex.measurableEquivRealProd ⁻¹' G) = 0
  rw [Complex.volume_preserving_equiv_real_prod.measure_preimage hG.nullMeasurableSet,
    Measure.volume_eq_prod, Measure.prod_apply hG]
  have hs (x : ℝ) : Prod.mk x ⁻¹' G = {g x} := rfl
  simp [hs]

theorem volume_frontier_below {g : ℝ → ℝ} (hg : Continuous g) :
    volume (frontier (below g)) = 0 := by
  rw [frontier_below hg]
  exact volume_graph_zero hg.measurable

/-- Off the limiting interface each indicator eventually takes its limiting value. -/
theorem ae_eventually_indicator_below {ι : Type*} {l : Filter ι} {g : ℝ → ℝ}
    {f : ι → ℝ → ℝ} (hg : Measurable g) (hf : ∀ x, Tendsto (fun n => f n x) l (𝓝 (g x))) :
    ∀ᵐ z : ℂ, ∀ᶠ n in l, (below (f n)).indicator (fun _ => (1 : ℝ)) z =
      (below g).indicator (fun _ => 1) z := by
  have hnull : ∀ᵐ z : ℂ, z.im ≠ g z.re := by
    simpa [ae_iff] using volume_graph_zero hg
  filter_upwards [hnull] with z hz
  rcases lt_or_gt_of_ne hz with h | h
  · filter_upwards [(hf z.re) (Ioi_mem_nhds h)] with n hn
    change z.im < f n z.re at hn
    simp [below, h, hn]
  · filter_upwards [(hf z.re) (Iio_mem_nhds h)] with n hn
    change f n z.re < z.im at hn
    simp [below, h.not_gt, hn.not_gt]

/-- Finite-exponent convergence on every set of finite area, in particular on compact sets. -/
theorem tendsto_eLpNorm_indicator_below {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hfm : ∀ n, Continuous (f n)) (hg : Continuous g)
    (hf : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x)))
    {K : Set ℂ} (hK : volume K ≠ ⊤) {p : ℝ≥0∞} (hp : p ≠ 0) (hpt : p ≠ ⊤) :
    Tendsto (fun n => eLpNorm ((below (f n)).indicator (fun _ => (1 : ℝ)) -
      (below g).indicator (fun _ => 1)) p (volume.restrict K)) atTop (𝓝 0) := by
  let F (n : ℕ) (z : ℂ) := (below (f n)).indicator (fun _ => (1 : ℝ)) z -
    (below g).indicator (fun _ => 1) z
  have ht : 0 < p.toReal := ENNReal.toReal_pos hp hpt
  have hc : ∀ᵐ z ∂volume.restrict K, ∀ᶠ n in atTop, F n z = 0 := by
    filter_upwards [ae_restrict_of_ae (s := K) (ae_eventually_indicator_below hg.measurable hf)]
      with z hz using hz.mono (fun n hn => sub_eq_zero.mpr hn)
  have hm (n : ℕ) : Measurable (F n) :=
    (measurable_const.indicator (isOpen_below (hfm n)).measurableSet).sub
      (measurable_const.indicator (isOpen_below hg).measurableSet)
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict K)
    (F := fun n z => ‖F n z‖ₑ ^ p.toReal) (f := fun _ => 0) (fun _ => 1)
    (fun n => ((hm n).enorm).pow_const _) (fun n => ?_) (by simpa using hK) (by
      filter_upwards [hc] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [hz] with n hn
      simp [hn, ENNReal.zero_rpow_of_pos ht])
  · simp only [lintegral_zero] at hlim
    have H := (ENNReal.continuous_rpow_const (y := 1 / p.toReal)).continuousAt.tendsto.comp hlim
    have e (n : ℕ) := eLpNorm_eq_lintegral_rpow_enorm_toReal hp hpt
      (hm n).aestronglyMeasurable (μ := volume.restrict K)
    change Tendsto (fun n => eLpNorm (F n) p (volume.restrict K)) atTop (𝓝 0)
    simp only [e]
    simpa [F, Function.comp_def, ENNReal.zero_rpow_of_pos (inv_pos.mpr ht)] using H
  · filter_upwards with z
    by_cases hn : z ∈ below (f n) <;> by_cases hz : z ∈ below g <;> simp [F, hn, hz, ENNReal.zero_rpow_of_pos ht]

theorem tsupport_laplacian_subset (φ : ℂ → ℝ) : tsupport (Δ φ) ⊆ tsupport φ := by
  apply closure_minimal _ isClosed_closure
  intro z hz
  by_contra hn
  have heq : φ =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp hn
  have h := (laplacian_congr_nhds heq).self_of_nhds
  change Δ φ z = (Δ (fun _ : ℂ => (0 : ℝ))) z at h
  exact hz (by simpa using h)

theorem setIntegral_mul_test {V : Set ℂ} {φ : ℂ → ℝ} (h : tsupport φ ⊆ V) (w : ℂ → ℝ) :
    (∫ z in V, w z * φ z) = ∫ z, w z * φ z := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  exact mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun h' => hz (h h')))

theorem WeakLap.mono {U V : Set ℂ} {u g : ℂ → ℝ} (h : WeakLap U u g) (hs : V ⊆ U) :
    WeakLap V u g := by
  intro φ hφ
  have hψ := testOn_mono hφ hs
  have he := h φ hψ
  have ht := tsupport_laplacian_subset φ
  rw [setIntegral_mul_test (ht.trans hψ.2.2), setIntegral_mul_test hψ.2.2] at he
  rwa [setIntegral_mul_test (ht.trans hφ.2.2), setIntegral_mul_test hφ.2.2]

theorem WeakSubharmonic.mono {U V : Set ℂ} {u : ℂ → ℝ} (h : WeakSubharmonic U u) (hs : V ⊆ U) :
    WeakSubharmonic V u := by
  intro φ hφ hn
  have ht := (tsupport_laplacian_subset φ).trans hφ.2.2
  have H := h φ (testOn_mono hφ hs) hn
  rw [setIntegral_mul_test (ht.trans hs)] at H
  rwa [setIntegral_mul_test ht]

theorem WeakSubharmonic.congr {U : Set ℂ} (hU : MeasurableSet U) {u v : ℂ → ℝ}
    (hu : WeakSubharmonic U u) (heq : EqOn u v U) : WeakSubharmonic U v := by
  intro φ hφ hn
  have he : (∫ z in U, v z * (Δ φ) z) = ∫ z in U, u z * (Δ φ) z :=
    setIntegral_congr_fun hU (fun z hz => by rw [heq hz])
  rw [he]
  exact hu φ hφ hn

end Muskat.Proof
