module

public import Muskat.Two.HydraulicProper

@[expose] public section

/-! The hydraulic Jacobian is positive almost everywhere, including for
rough interfaces. On either open phase the critical set of a nonconstant
holomorphic coordinate is discrete, and the graph is a planar null set. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

theorem WeakSpatialGradient.classical_on {u : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient u D)
    {U : Set ℂ} (hU : IsOpen U) (hu : ∀ z ∈ U, ContDiffAt ℝ 1 u z) :
    ∀ᵐ z : ℂ, z ∈ U → (D z).re = spatialD 1 u z ∧ (D z).im = spatialD Complex.I u z := by
  have cmp (e : ℂ) (A : ℂ →L[ℝ] ℝ) (he : ∀ φ : ℂ → ℝ, IsTestOn univ φ →
      (∫ z, u z*spatialD e φ z) = -(∫ z,A (D z)*φ z)) :
      ∀ᵐ z : ℂ, z ∈ U → A (D z) = spatialD e u z := by
    let d := spatialD e u
    have cd (z) (hz : z ∈ U) : ContinuousAt d z :=
      (spatialD_contDiffAt (hu z hz) (m := 0) (by decide) e).continuousAt
    have hi := locallyIntegrable_of_compact_memLp (fun K hK => (hw.1 K hK).2.continuousLinearMap_comp A)
    have hd : LocallyIntegrableOn d U volume := (show ContinuousOn d U from fun z hz => (cd z hz).continuousWithinAt).locallyIntegrableOn hU.measurableSet
    have hh := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun z => A (D z)-d z) ((hi.locallyIntegrableOn U).sub hd) (by
      intro φ hφ hc hs
      let hT : IsTestOn univ φ := ⟨hφ,hc,subset_univ _⟩
      have ht := spatialD_test hT e
      have hu' (z) (hz : z ∈ U) := (hu z hz).continuousAt
      have h₁ := integrable_mul_compact hφ.continuous hc (fun z hz => cd z (hs hz))
      have h₂ := integrable_mul_compact ht.1.continuous ht.2.1 (fun z hz => hu' z (hs (spatialD_tsupport_subset e φ hz)))
      have h₃ := integrable_mul_compact hφ.continuous hc (fun z hz => hu' z (hs hz))
      have h₄ : Integrable (fun z => A (D z)*φ z) := hi.integrable_smul_right_of_hasCompactSupport hφ.continuous hc
      have byParts : (∫ z,u z*spatialD e φ z) = -(∫ z,d z*φ z) :=
        integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ h₂ h₃ (fun z hz => (hu z (hs hz)).differentiableAt (by decide))
          (fun z _ => hφ.differentiable (by simp) z)
      have eq := neg_injective ((he φ hT).symm.trans byParts)
      have het (z) : φ z • (A (D z)-d z) = A (D z)*φ z-d z*φ z := by rw [smul_eq_mul]; ring
      simp only [het,integral_sub h₄ h₁,eq,sub_self])
    exact hh.mono fun z hz hm => sub_eq_zero.mp (hz hm)
  filter_upwards [cmp 1 Complex.reCLM (fun φ hφ => (hw.2 φ hφ).1),
    cmp Complex.I Complex.imCLM (fun φ hφ => (hw.2 φ hφ).2)] with z h h' using fun hz => ⟨h hz,h' hz⟩

theorem phase_gradient_ne_zero {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I}
    (H : HydraulicState S t) (upper : Bool) :
    ∀ᵐ z ∂volume.restrict (openPhase (S.f t) upper), hydraulicGradient S t z ≠ 0 := by
  let U := openPhase (S.f t) upper
  let k := if upper then S.μUpper else S.μLower
  let F (z : ℂ) : ℂ := ⟨H.stream z,H.conjugate z/k⟩
  have cp := (S.lipschitz.choose_spec t t.property).continuous
  have hu : IsOpen U := isOpen_phase cp upper
  have co : IsConnected U := isConnected_phase cp upper
  have hk : k ≠ 0 := by cases upper <;> first | exact S.viscosities.1.ne' | exact S.viscosities.2.ne'
  have hphase (z) (hz : z ∈ U) : viscosityAt S t z = k := by
    cases upper
    · exact if_pos (show z.im < S.f t z.re from hz)
    · exact if_neg (show S.f t z.re < z.im from hz).not_gt
  have ha : AnalyticOnNhd ℂ F U := analytic_constant_phase H.stream_cont H.conjugate_cont H.stream_gradient H.conjugate_gradient hu hk hphase
  have han (z) (hz : z ∈ U) : AnalyticAt ℝ H.stream z :=
    (Complex.reCLM.analyticAt (F z)).comp ((ha z hz).restrictScalars (𝕜 := ℝ))
  have hg := H.stream_gradient.classical_on hu (fun z hz => (han z hz).contDiffAt)
  have he : ∀ᵐ z ∂volume.restrict U, deriv F z ≠ 0 := by
    rcases ha.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected co.isPreconnected with hh|hh
    · obtain ⟨a,h⟩ := hu.exists_is_const_of_deriv_eq_zero co.isPreconnected ha.differentiableOn hh
      exact False.elim (hydraulic_phase_nonconstant hμ H upper a.re (fun z hz => congrArg Complex.re (h z hz)))
    · exact ae_restrict_le_codiscreteWithin hu.measurableSet hh
  filter_upwards [he,ae_restrict_of_ae (s := U) hg, self_mem_ae_restrict (μ := (volume : Measure ℂ)) hu.measurableSet] with z hne hg hz
  have dF := (ha z hz).differentiableAt.hasDerivAt
  have hdu : HasFDerivAt H.stream _ z := Complex.reCLM.hasFDerivAt.comp z (dF.hasFDerivAt.restrictScalars ℝ)
  obtain ⟨hx,hy⟩ := hg hz
  intro hzero
  apply hne
  apply Complex.ext
  · rw [spatialD,hdu.fderiv,hzero] at hx
    change (0:ℂ).re = (1*deriv F z).re at hx
    simpa only [one_mul,Complex.zero_re] using hx.symm
  · rw [spatialD,hdu.fderiv,hzero] at hy
    change (0:ℂ).im = (Complex.I*deriv F z).re at hy
    simpa only [Complex.I_mul_re,Complex.zero_im,zero_eq_neg] using hy

def hydraulicJacobian {I : Set ℝ} (S : TwoFluid I) (t : ℝ) (z : ℂ) :=
  viscosityAt S t z * ‖hydraulicGradient S t z‖^2

theorem hydraulicJacobian_positive {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I} (H : HydraulicState S t) :
    ∀ᵐ z : ℂ, 0 < hydraulicJacobian S t z := by
  have cp := (S.lipschitz.choose_spec t t.property).continuous
  have hlow := (ae_restrict_iff' (isOpen_phase cp false).measurableSet).mp (phase_gradient_ne_zero hμ H false)
  have hhigh := (ae_restrict_iff' (isOpen_phase cp true).measurableSet).mp (phase_gradient_ne_zero hμ H true)
  have hn : ∀ᵐ z : ℂ, z.im ≠ S.f t z.re := by simpa [ae_iff] using volume_graph_zero cp.measurable
  filter_upwards [hlow,hhigh,hn] with z h₁ h₂ hz
  have h : hydraulicGradient S t z ≠ 0 := (lt_or_gt_of_ne hz).elim (fun h => h₁ h) (fun h => h₂ h)
  exact mul_pos ((lt_min S.viscosities.1 S.viscosities.2).trans_le (phase_range _ _ _ z).1) (sq_pos_of_pos (norm_pos_iff.mpr h))

end Muskat.Two
