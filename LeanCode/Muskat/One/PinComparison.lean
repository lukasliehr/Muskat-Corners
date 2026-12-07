module

public import Muskat.One.PinDomain
public import Muskat.One.EnergyBoundary

@[expose] public section

/-! # Boundary barriers on the punctured disk -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

theorem weakSubharmonic_of_ordered_sources {U : Set ℂ} (hU : IsOpen U) {f g h k : ℂ → ℝ}
    (cf : ContinuousOn f U) (cg : ContinuousOn g U) (hf : WeakLap U f h) (hg : WeakLap U g k)
    (ih : LocallyIntegrable h) (ik : LocallyIntegrable k) (hle : k ≤ᵐ[volume.restrict U] h) :
    WeakSubharmonic U (f-g) := by
  intro φ hφ hn
  obtain ⟨hlc,hlk⟩ := test_laplacian_regular hφ
  have int {w : ℂ → ℝ} (cw : ContinuousOn w U) := integrable_mul_compact (u := w) hlc hlk
    (fun z hz => cw.continuousAt (hU.mem_nhds (hφ.2.2 (tsupport_laplacian_subset φ hz))))
  have H := integral_mono_ae
    (ik.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1).integrableOn
    (ih.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1).integrableOn
    (hle.mono fun z hz => mul_le_mul_of_nonneg_right hz (hn z))
  simp only [Pi.sub_apply,sub_mul,integral_sub (int cf).integrableOn (int cg).integrableOn,hf φ hφ,hg φ hφ]
  exact sub_nonneg.mpr H

theorem weakLap_neg {U : Set ℂ} {u h : ℂ → ℝ} (hu : WeakLap U u h) : WeakLap U (-u) (-h) := by
  simpa only [neg_one_smul] using hu.smul (-1)

def logRise (e s : ℝ) (z : ℂ) := s/(Real.log (5/2)-Real.log e)*(Real.log ‖z‖-Real.log e)

theorem logRise_harmonic (e s : ℝ) : HarmonicOnNhd (logRise e s) ({0}ᶜ : Set ℂ) := by
  intro z hz
  exact (((AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z) analyticAt_id hz).sub (harmonicAt_const _)).const_smul
    (c := s/(Real.log (5/2)-Real.log e)))

/-- The harmonic logarithmic upper bound enforces the inner boundary trace. -/
theorem pinned_log_upper {e s : ℝ} (he : 0 < e) (he₁ : e ≤ 1/2) {v : EnergyPair} {u : ℂ → ℝ}
    {h : RealField} (hv : v ∈ affineEnergy (pinDomain e) (testJet ⊤ (capLift s)))
    (hval : u =ᵐ[volume] v.1) (cu : ContinuousOn u (pinDomain e)) (hs : WeakLap (pinDomain e) u h)
    (hh : 0 ≤ h) :
    ∀ x ∈ pinDomain e, u x ≤ s/(Real.log (5/2)-Real.log e)*(Real.log ‖x‖-Real.log e) := by
  let U := pinDomain e
  have hopen : IsOpen ({0}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
  have hV : closure (↑U : Set ℂ) ⊆ ({0}ᶜ : Set ℂ) := fun z hz =>
    norm_pos_iff.mp (he.trans_le (pinDomain_bounds hz).1)
  have hc : ContDiffOn ℝ ∞ (logRise e s) ({0}ᶜ : Set ℂ) := fun z hz =>
    ((HarmonicAt.analyticAt (logRise_harmonic e s z hz)).contDiffAt).contDiffWithinAt
  have har := (logRise_harmonic e s).mono (subset_closure.trans hV)
  apply affine_comparison (pinDomain_compact e) hopen hV (capLift s) hv hval cu hc
  · intro z hz
    rcases pinDomain_frontier hz with hi | ho
    · simp [capLift_inner s (hi ▸ he₁),logRise,hi]
    · have hR : e < 5/2 := by linarith
      rw [capLift_outer s ho,logRise,ho,div_mul_cancel₀ _ (sub_ne_zero.mpr (Real.log_lt_log he hR).ne')]
  · exact weakSubharmonic_of_ordered_sources U.isOpen cu (hc.continuousOn.mono (subset_closure.trans hV))
      hs (weakLap_zero_of_harmonic U.isOpen har) ((Lp.memLp h).locallyIntegrable (by norm_num))
      continuous_const.locallyIntegrable (ae_restrict_of_ae ((Lp.coeFn_nonneg _).mpr hh))

/-- A quadratic minorant meets the prescribed outer value even when an
inner pin is present. -/
theorem pinned_quadratic_lower {e s : ℝ} (hs₀ : 0 ≤ s) (he₁ : e ≤ 1/2) {v : EnergyPair} {u : ℂ → ℝ}
    {h : RealField} (hv : v ∈ affineEnergy (pinDomain e) (testJet ⊤ (capLift s)))
    (hval : u =ᵐ[volume] v.1) (cu : ContinuousOn u (pinDomain e)) (hs : WeakLap (pinDomain e) u h)
    (hh : ∀ᵐ z ∂(volume : Measure ℂ), h z ≤ 1) :
    ∀ x ∈ pinDomain e, capQuadratic s x ≤ u x := by
  let U := pinDomain e
  have hv' : -v ∈ affineEnergy U (testJet ⊤ (-(capLift s))) := by
    change -v - (testJetLinear ⊤) (-(capLift s)) ∈ dirichletSpace U
    rw [map_neg]
    rw [show -v - -(testJetLinear ⊤ (capLift s)) = -(v-testJet ⊤ (capLift s)) by change -v - -(testJet ⊤ (capLift s)) = _; abel]
    exact (dirichletSpace U).neg_mem hv
  have hv'' : (-u) =ᵐ[volume] (-v).1 := hval.neg.trans (Lp.coeFn_neg v.1).symm
  have cb := capQuadratic_smooth s
  have hq : WeakLap U (capQuadratic s) (fun _ => 4*(1+s)) := by
    have H := weakLap_of_contDiffAt U.isOpen.measurableSet (u := capQuadratic s)
      (fun _ _ => (cb.of_le (by decide : (2 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt)
    rwa [funext (capQuadratic_laplacian s)] at H
  have H := affine_comparison (pinDomain_compact e) isOpen_univ (subset_univ _)
    (-(capLift s)) hv' hv'' cu.neg cb.neg.contDiffOn (B := -(capQuadratic s)) (by
      intro z hz
      change -(capLift s z) ≤ -capQuadratic s z
      apply neg_le_neg
      rw [capQuadratic_norm]
      rcases pinDomain_frontier hz with hi | ho
      · rw [capLift_inner s (hi ▸ he₁),hi]
        have he₀ := hi ▸ norm_nonneg z
        have hsq : e^2 ≤ (1/2:ℝ)^2 := sq_le_sq₀ he₀ (by norm_num) |>.mpr he₁
        nlinarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1+s by linarith)]
      · rw [capLift_outer s ho,ho,sub_self,mul_zero,add_zero]) (by
      apply weakSubharmonic_of_ordered_sources U.isOpen cu.neg cb.continuous.neg.continuousOn (weakLap_neg hs) (weakLap_neg hq)
        ((Lp.memLp h).locallyIntegrable (by norm_num)).neg continuous_const.locallyIntegrable
      filter_upwards [ae_restrict_of_ae hh] with z hz
      change -(4*(1+s)) ≤ -h z; linarith)
  intro x hx
  exact neg_le_neg_iff.mp (H x hx)

end Muskat.Proof
