module

public import Muskat.Two.MomentGrowth

@[expose] public section

/-! Identification of the explicit continuous stream with the supplied
velocity in equal viscosity. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

/-- Subquadratic dissipation uniquely selects the rotated weak gradient
of the explicit logarithmic stream, in exactly the Darcy velocity's two
components. The identities also supply local H¹ regularity of the stream. -/
theorem equalSelection {I : Set ℝ} (S : TwoFluid I) {t : ℝ} (ht : t ∈ I)
    (hμ : S.μLower = S.μUpper) {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    let w := correctedStream (equalStreamCoeff S) (S.f t)
    (∫ z, (S.u t z).re * φ z) = ∫ z, w z * spatialD Complex.I φ z ∧
    (∫ z, (S.u t z).im * φ z) = -(∫ z, w z * spatialD 1 φ z) := by
  let c := equalStreamCoeff S
  let w := correctedStream c (S.f t)
  let u₁ := fun z => (S.u t z).re
  let u₂ := fun z => (S.u t z).im
  let R (n : ℕ) : ℝ := n+1
  let P (u ψ : ℂ → ℝ) (n : ℕ) := ∫ z, meanWeight z * testMoment u ψ (R n • z)
  have hc : Continuous w := (continuous_correctedStream S c).comp
    ((continuous_const (y := (⟨t,ht⟩ : I))).prodMk continuous_id)
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  have hw := hc.locallyIntegrable (μ := volume)
  have h₁ : LocallyIntegrable u₁ := component_locallyIntegrable S ht Complex.reCLM
  have h₂ : LocallyIntegrable u₂ := component_locallyIntegrable S ht Complex.imCLM
  have hU : LocallyIntegrable (S.u t) := by
    obtain ⟨_,hK,_⟩ := S.darcy t ht
    rw [locallyIntegrable_iff]
    intro K hK'
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK'.measure_lt_top.ne
    exact (hK _ hK').2.integrable (by norm_num)
  obtain ⟨a,ha,ha',hgrowth⟩ := velocity_l1_growth S hμ
  obtain ⟨C,hC,hgrow⟩ := hgrowth t ht
  have hul {u : ℂ → ℝ} (hu : LocallyIntegrable u) (hub : ∀ z, ‖u z‖ ≤ ‖S.u t z‖) :
      Tendsto (P u φ) atTop (𝓝 0) := by
    apply mean_testMoment_tendsto_zero hu hφ hC ha ha'
    intro R hr
    have huB := hu.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)
    have hUB := hU.integrableOn_isCompact (isCompact_closedBall (0 : ℂ) R)
    exact (integral_mono (huB.mono_set Metric.ball_subset_closedBall).norm
      (hUB.mono_set Metric.ball_subset_closedBall).norm hub).trans (hgrow R hr)
  have h1 := hul h₁ (fun z => Complex.abs_re_le_norm _)
  have h2 := hul h₂ (fun z => Complex.abs_im_le_norm _)
  have hs := correctedStream_blowdown (hL _ ht).continuous (hH _ ht) c
  have hq (e : ℂ) : Tendsto (P w (spatialD e φ)) atTop (𝓝 0) :=
    mean_derivativeMoment_tendsto_zero hw hφ e hs
  obtain ⟨hr₁,hr₂⟩ := equalVelocityResidual_harmonic S ht hμ hφ
  change HarmonicOnNhd (testMoment u₁ φ - testMoment w (spatialD Complex.I φ)) univ at hr₁
  change HarmonicOnNhd (testMoment u₂ φ + testMoment w (spatialD 1 φ)) univ at hr₂
  let m := ∫ z, meanWeight z
  have hm : 0 < m := meanWeight_mass_pos
  have hi {u ψ : ℂ → ℝ} (hu : LocallyIntegrable u) (hψ : IsTestOn univ ψ) (n : ℕ) :
      Integrable (fun z => meanWeight z * testMoment u ψ (R n • z)) := by
    exact (meanWeight_smooth.continuous.mul ((testMoment_smooth hu hψ).continuous.comp
      ((continuous_const (y := R n)).smul continuous_id))).integrable_of_hasCompactSupport meanWeight_compact.mul_right
  have hm₁ (n) : P u₁ φ n - P w (spatialD Complex.I φ) n =
      m * (testMoment u₁ φ 0 - testMoment w (spatialD Complex.I φ) 0) := by
    have hh := harmonic_weightedMean hr₁ (R n)
    simpa only [P,Pi.sub_apply,mul_sub,integral_sub (hi h₁ hφ n) (hi hw (spatialD_test hφ _) n)] using hh
  have hm₂ (n) : P u₂ φ n + P w (spatialD 1 φ) n =
      m * (testMoment u₂ φ 0 + testMoment w (spatialD 1 φ) 0) := by
    have hh := harmonic_weightedMean hr₂ (R n)
    simpa only [P,Pi.add_apply,mul_add,integral_add (hi h₂ hφ n) (hi hw (spatialD_test hφ _) n)] using hh
  have hr₁' := h1.sub (hq Complex.I)
  have hr₂' := h2.add (hq 1)
  simp only [hm₁,sub_self] at hr₁'
  simp only [hm₂,add_zero] at hr₂'
  have hz₁ := (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hr₁')).resolve_left hm.ne'
  have hz₂ := (mul_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hr₂')).resolve_left hm.ne'
  exact ⟨by simpa only [testMoment,add_zero] using sub_eq_zero.mp hz₁,
    by simpa only [testMoment,add_zero] using eq_neg_iff_add_eq_zero.mpr hz₂⟩

end Muskat.Two
