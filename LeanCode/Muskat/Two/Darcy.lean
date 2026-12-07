module

public import Muskat.Analysis.Weak

@[expose] public section

/-! Spatial Darcy and spacetime transport laws for the public two-fluid class. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

/-- Uniform continuity in time and the slice-wise Lipschitz bound give a
jointly continuous height, including at the endpoints of the time set. -/
theorem continuousHeight {I : Set ℝ} (S : TwoFluid I) :
    Continuous (fun w : I × ℝ => S.f w.1 w.2) := by
  obtain ⟨L, hL⟩ := S.lipschitz
  apply continuous_iff_continuousAt.mpr
  intro w
  have ht : Tendsto (fun z : I × ℝ => (z.1 : ℝ)) (𝓝 w) (𝓝[I] w.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_subtype_val.comp continuous_fst).tendsto w)
      (Eventually.of_forall fun z => z.1.2)
  have hu : TendstoUniformly (fun z : I × ℝ => S.f z.1) (S.f w.1) (𝓝 w) :=
    fun U hU => ht.eventually (S.timeContinuous _ w.1.2 U hU)
  exact hu.tendsto_comp (hL _ w.1.2).continuous.continuousAt (continuous_snd.tendsto w)

/-- Multiplication by a two-valued coefficient preserves local square integrability. -/
theorem phaseValue_mul_memLp {g : ℝ → ℝ} (hg : Continuous g) (l u : ℝ)
    {ν : Measure ℂ} {v : ℂ → ℝ} (hv : MemLp v 2 ν) :
    MemLp (fun z => phaseValue g l u z * v z) 2 ν := by
  classical
  have hm := (Proof.isOpen_below hg).measurableSet
  have h := MemLp.piecewise hm.nullMeasurableSet ((hv.const_mul l).restrict _) ((hv.const_mul u).restrict _)
  convert h using 1
  funext z
  by_cases hz : z ∈ below g
  · have hz' : z.im < g z.re := hz
    simp [Set.piecewise, phaseValue, hz, hz']
  · have hz' : ¬ z.im < g z.re := hz
    simp [Set.piecewise, phaseValue, hz, hz']

/-- At each time there is one pressure with locally square integrable Darcy
components. The three integral identities give its two weak derivatives and
the global divergence law. -/
theorem darcyComponents {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I) :
    let μ := phaseValue (S.f t) S.μLower S.μUpper
    let ρ := phaseValue (S.f t) S.ρLower S.ρUpper
    ∃ P : ℂ → ℝ,
      (∀ K : Set ℂ, IsCompact K →
        MemLp P 2 (volume.restrict K) ∧ MemLp (S.u t) 2 (volume.restrict K) ∧
        MemLp (fun z => μ z * (S.u t z).re) 2 (volume.restrict K) ∧
        MemLp (fun z => μ z * (S.u t z).im + ρ z) 2 (volume.restrict K)) ∧
      ∀ φ : ℂ → ℝ, IsTestOn univ φ →
        (∫ z, P z * fderiv ℝ φ z 1) = (∫ z, μ z * (S.u t z).re * φ z) ∧
        (∫ z, P z * fderiv ℝ φ z Complex.I) =
          (∫ z, (μ z * (S.u t z).im + ρ z) * φ z) ∧
        (∫ z, fderiv ℝ φ z (S.u t z)) = 0 := by
  obtain ⟨P, hK, hD⟩ := S.darcy t ht
  obtain ⟨L, hL⟩ := S.lipschitz
  have hc := (hL t ht).continuous
  refine ⟨P, ?_, ?_⟩
  · intro K hcompact
    obtain ⟨hp,hu⟩ := hK K hcompact
    letI : IsFiniteMeasure (volume.restrict K) :=
      isFiniteMeasure_restrict.mpr hcompact.measure_lt_top.ne
    have hρ := phaseValue_mul_memLp hc S.ρLower S.ρUpper
      (ν := volume.restrict K) (memLp_const (1 : ℝ))
    refine ⟨hp, hu, phaseValue_mul_memLp hc _ _ (hu.continuousLinearMap_comp Complex.reCLM), ?_⟩
    exact (phaseValue_mul_memLp hc _ _ (hu.continuousLinearMap_comp Complex.imCLM)).add
      (by simpa using hρ)
  · intro φ hφ
    have h := hD φ hφ
    refine ⟨?_, ?_, h.2⟩
    · simpa [Complex.inner] using h.1 1
    · simpa [Complex.inner, Complex.mul_re] using h.1 Complex.I

/-- Applying the weak Darcy identities to the two derivatives of a test
eliminates the pressure by equality of its paired mixed derivatives. This is
the curl-free equation used to construct the transmission stream. -/
theorem darcyCurl {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    let μ := phaseValue (S.f t) S.μLower S.μUpper
    let ρ := phaseValue (S.f t) S.ρLower S.ρUpper
    (∫ z, μ z * (S.u t z).re * fderiv ℝ φ z Complex.I) =
      ∫ z, (μ z * (S.u t z).im + ρ z) * fderiv ℝ φ z 1 := by
  obtain ⟨P,_,h⟩ := darcyComponents S ht
  have hd : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.1.fderiv_right (by simp)
  have htest (v : ℂ) : IsTestOn univ (fun z => fderiv ℝ φ z v) :=
    ⟨hd.clm_apply contDiff_const, hφ.2.1.fderiv_apply ℝ v, subset_univ _⟩
  dsimp only
  rw [← (h _ (htest Complex.I)).1, ← (h _ (htest 1)).2.1]
  congr 1
  funext z
  congr 1
  simp only [fderiv_clm_apply (hd.differentiable (by simp) z) (differentiableAt_const _)]
  simp
  exact hφ.1.contDiffAt.isSymmSndFDerivAt (by simp) _ _

/-- Each contribution to the spacetime transport test is an integrable function.
Consequently the subgraph identity can be split into time and spatial moments. -/
theorem transportComponents {I : Set ℝ} (S : TwoFluid I) {φ : ℝ × ℂ → ℝ}
    (hφ : IsTestOn (interior I ×ˢ univ) φ) :
    let D := {w : ℝ × ℂ | w.1 ∈ I ∧ w.2 ∈ below (S.f w.1)}
    let ft := fun w => fderiv ℝ φ w (1,0)
    let adv := fun w : ℝ × ℂ => fderiv ℝ φ w (0,S.u w.1 w.2)
    Integrable ft ∧ Integrable adv ∧ (∫ w in D, ft w) = -(∫ w in D, adv w) := by
  dsimp only
  have hc := hφ.1.continuous_fderiv (by simp)
  have hft : Integrable (fun w => fderiv ℝ φ w (1,0)) :=
    (hc.clm_apply continuous_const).integrable_of_hasCompactSupport (hφ.2.1.fderiv_apply ℝ (1,0))
  have hK : IsCompact (tsupport φ) := hφ.2.1
  have hu := S.integrable.integrableOn_compact_subset
    (hφ.2.2.trans (Set.prod_mono_left interior_subset)) hK
  obtain ⟨C,hC⟩ := (hφ.2.1.fderiv ℝ).exists_bound_of_continuous hc
  have hg : Integrable (fun w : ℝ × ℂ => fderiv ℝ φ w (0,S.u w.1 w.2)) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
    · apply (hu.norm.const_mul C).mono'
      · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
          (hc.aestronglyMeasurable.prodMk (aestronglyMeasurable_const.prodMk hu.1))
      · filter_upwards with w
        calc
          _ ≤ ‖fderiv ℝ φ w‖ * ‖((0,S.u w.1 w.2) : ℝ × ℂ)‖ :=
            ContinuousLinearMap.le_opNorm _ _
          _ ≤ C * ‖Function.uncurry S.u w‖ := by
            simpa [Prod.norm_def, Function.uncurry_def] using
              mul_le_mul_of_nonneg_right (hC w) (norm_nonneg (S.u w.1 w.2))
    · intro w hw
      by_contra hn
      exact hw (by simp [fderiv_of_notMem_tsupport ℝ hn])
  refine ⟨hft,hg,eq_neg_of_add_eq_zero_left ?_⟩
  rw [← integral_add hft.integrableOn hg.integrableOn]
  simpa only [← map_add, Prod.mk_add_mk, add_zero, zero_add] using S.transport φ hφ

end Muskat.Two
