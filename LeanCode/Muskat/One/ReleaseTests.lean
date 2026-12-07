module

public import Muskat.One.Spatial
public import Muskat.Analysis.ConformalDomains

@[expose] public section

/-! # The Dirichlet tests for the exact release-time formula -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff Laplacian
namespace Muskat.Proof

/-- Sources of the release tests after restricting the evolution to a domain. -/
theorem witness_indicator_on (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) (U : Set ℂ) :
    HasIndicatorLaplacian (witness S t) (below (S.f t) \ below (S.f 0)) U := by
  apply (weakLap_indicator_iff _ _).mp ((witness_weak S ht).mono (subset_univ U))
  exact (pressure_domain_isOpen (S.pressure t ht)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet

theorem integrableOn_test_product {U : Set ℂ} (hb : Bornology.IsBounded U)
    {f φ : ℂ → ℝ} (hf : ContinuousOn f (closure U))
    (hφ : IsTestOn U φ) : IntegrableOn (fun z => f z * (Δ φ) z) U := by
  have hc := hf.mul (test_laplacian_regular hφ).1.continuousOn
  exact (hc.integrableOn_compact hb.isCompact_closure).mono_set subset_closure

/-- The weak source of t a − Vₜ − q is nonnegative on every test domain,
including domains which meet the current free boundary. -/
theorem release_test_subharmonic (S : OneFluid) {t : ℝ} (ht : 0 ≤ t)
    {c : ℂ} (Ω : ReleaseTest (below (S.f 0)) (S.p 0) c) :
    WeakSubharmonic Ω.domain (fun z => t * Ω.a z - witness S t z - Ω.q z) := by
  intro φ hφ hn
  have hia := integrableOn_test_product Ω.bounded Ω.a_cont hφ
  have hiw := integrableOn_test_product Ω.bounded
    (witness_continuous S t).continuousOn hφ
  have hiq := integrableOn_test_product Ω.bounded Ω.q_cont hφ
  have hw := witness_indicator_on S ht Ω.domain φ hφ
  have hq := Ω.q_poisson φ hφ
  have ha := weakLap_zero_of_harmonic Ω.isOpen Ω.a_harmonic φ hφ
  simp only [Pi.zero_apply, zero_mul, integral_zero] at ha
  change (∫ z in Ω.domain, -Ω.q z * (Δ φ) z) = _ at hq
  simp only [neg_mul, integral_neg] at hq
  have hm : (∫ z in Ω.domain ∩ (below (S.f t) \ below (S.f 0)), φ z) ≤
      ∫ z in Ω.domain ∩ (Ω.domain \ below (S.f 0)), φ z := by
    apply setIntegral_mono_set (hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).integrableOn
      (Filter.Eventually.of_forall hn)
    apply Filter.Eventually.of_forall
    intro z hz
    exact ⟨hz.1, hz.1, hz.2.2⟩
  have hi : IntegrableOn (fun z => t * (Ω.a z * (Δ φ) z) - witness S t z * (Δ φ) z) Ω.domain :=
    (hia.const_mul t).sub hiw
  simp only [sub_mul, mul_assoc]
  rw [integral_sub hi hiq, integral_sub (hia.const_mul t) hiw,
    integral_const_mul, ha, mul_zero, zero_sub, hw]
  linarith

/-- A nonnegative numerator for every release test. -/
theorem release_test_q_nonneg {D : Set ℂ} {p : ℂ → ℝ} {c : ℂ} (Ω : ReleaseTest D p c)
    {z : ℂ} (hz : z ∈ Ω.domain) : 0 ≤ Ω.q z := by
  have hsub : WeakSubharmonic Ω.domain (fun z => -Ω.q z) := by
    intro φ hφ hn
    rw [Ω.q_poisson φ hφ]
    exact integral_nonneg hn
  have hb (x) (hx : x ∈ frontier Ω.domain) : -Ω.q x ≤ 0 := by simp [Ω.q_boundary x hx]
  exact neg_nonpos.mp (weak_bounded_maximum Ω.isOpen Ω.bounded Ω.q_cont.neg hsub hb z hz)

/-- Contact budget at the endpoint, with neither a flank nor a corner hypothesis. -/
theorem budget (S : OneFluid) (x₀ : ℝ)
    (Ω : ReleaseTest (below (S.f 0)) (S.p 0) (apex (S.f 0) x₀)) :
    S.releaseTime x₀ * Ω.a (apex (S.f 0) x₀) ≤ Ω.q (apex (S.f 0) x₀) := by
  let T := S.releaseTime x₀
  let c := apex (S.f 0) x₀
  have hT : 0 ≤ T := releaseTime_nonneg S x₀
  have hc := ((Ω.a_cont.const_mul T).sub (witness_continuous S T).continuousOn).sub Ω.q_cont
  have boundary (z) (hz : z ∈ frontier Ω.domain) :
      T * Ω.a z - witness S T z - Ω.q z ≤ 0 := by
    rw [Ω.a_boundary z hz, Ω.q_boundary z hz, sub_zero, sub_nonpos]
    rcases hT.eq_or_lt with he | hp
    · simp [← he]
    · have h := (pressure_increment_bounds S (s := 0) le_rfl hp z).1
      simpa using h
  have h := weak_bounded_maximum Ω.isOpen Ω.bounded hc
    (release_test_subharmonic S hT Ω) boundary c Ω.tip
  change T * Ω.a c - witness S T c - Ω.q c ≤ 0 at h
  have hw : witness S T c = 0 := witness_zero_at_release S x₀
  simpa [hw] using h

/-- Lower bounds and arbitrarily close upper tests characterize a real infimum. -/
theorem infByTests {T : ℝ} {Q : Set ℝ} (lower : ∀ q ∈ Q, T ≤ q)
    (test : ∀ s > T, ∃ q ∈ Q, q < s) : T = sInf Q := by
  obtain ⟨q, hq, _⟩ := test (T + 1) (by linarith)
  apply le_antisymm (le_csInf ⟨q, hq⟩ lower)
  by_contra! h
  obtain ⟨r, hr, hlt⟩ := test (sInf Q) h
  exact (not_lt_of_ge (csInf_le (show BddBelow Q from ⟨T, lower⟩) hr)) hlt

/-- In a released inner domain the witness itself provides a particular
solution for the Poisson test. Only harmonic Dirichlet lifts are needed. -/
def releaseTestOfLifts (S : OneFluid) {s : ℝ} (hs : 0 ≤ s)
    {c : ℂ} {U : Set ℂ} (hU : IsOpen U) (hn : IsConnected U)
    (hb : Bornology.IsBounded U) (hC : HasC2Boundary U) (hc : c ∈ U)
    (hsub : closure U ⊆ below (S.f s)) {a H : ℂ → ℝ}
    (hac : ContinuousOn a (closure U)) (ha : HarmonicOnNhd a U)
    (haB : EqOn a (S.p 0) (frontier U))
    (hHc : ContinuousOn H (closure U)) (hH : HarmonicOnNhd H U)
    (hHB : EqOn H (fun z => witness S s z - s * S.p 0 z) (frontier U)) :
    ReleaseTest (below (S.f 0)) (S.p 0) c where
  domain := U
  isOpen := hU
  connected := hn
  bounded := hb
  boundary := hC
  tip := hc
  a := a
  a_cont := hac
  a_harmonic := ha
  a_boundary := fun _ hz => haB hz
  q := fun z => H z + s * a z - witness S s z
  q_cont := (hHc.add (hac.const_mul s)).sub (witness_continuous S s).continuousOn
  q_boundary := by
    intro z hz
    rw [show H z = witness S s z - s * S.p 0 z from hHB hz, haB hz]
    ring
  q_poisson := by
    let h : ℂ → ℝ := fun z => H z + s * a z
    have hh : HarmonicOnNhd h U := hH.add (ha.const_smul (c := s))
    intro φ hφ
    have harm := weakLap_zero_of_harmonic hU hh φ hφ
    simp only [Pi.zero_apply, zero_mul, integral_zero] at harm
    have hi : IntegrableOn (fun z => h z * (Δ φ) z) U :=
      integrableOn_test_product hb (hHc.add (hac.const_mul s)) hφ
    have hwi := integrableOn_test_product hb (witness_continuous S s).continuousOn hφ
    change (∫ z in U, -(h z - witness S s z) * (Δ φ) z) = _
    simp only [neg_sub, sub_mul, integral_sub hwi hi, harm, sub_zero]
    rw [witness_indicator_on S hs U φ hφ]
    have hsets : U ∩ (below (S.f s) \ below (S.f 0)) = U ∩ (U \ below (S.f 0)) := by
      ext z
      constructor
      · rintro ⟨hz, _, hd⟩
        exact ⟨hz, hz, hd⟩
      · rintro ⟨hz, _, hd⟩
        exact ⟨hz, hsub (subset_closure hz), hd⟩
    rw [hsets]

/-- After release a positive-denominator Dirichlet test beats the elapsed time. -/
theorem strictTest (S : OneFluid) (x₀ : ℝ) {s : ℝ} (ht : S.releaseTime x₀ < s) :
    ∃ Ω : ReleaseTest (below (S.f 0)) (S.p 0) (apex (S.f 0) x₀),
      0 < Ω.a (apex (S.f 0) x₀) ∧ Ω.q (apex (S.f 0) x₀) / Ω.a (apex (S.f 0) x₀) < s := by
  let c := apex (S.f 0) x₀
  let b := fun z => witness S s z - s * S.p 0 z
  let D := below (S.f s)
  have hs : 0 < s := (releaseTime_nonneg S x₀).trans_lt ht
  have hc : c ∈ D := strict_lift_after_release S ht
  have hv : 0 < witness S s c := (witness_pos_iff S hs c).mpr hc
  have hbc : Continuous b := (witness_continuous S s).sub ((S.pressure 0 le_rfl).1.const_mul s)
  obtain ⟨⟨M, hM⟩, hout⟩ := loading_defect S hs
  obtain ⟨B,hB⟩ := S.bounded
  let pole : ℂ := ⟨0, B+s+1⟩
  let l := fun z : ℂ => Real.log ‖z-pole‖
  have hd {z : ℂ} (hz : z ∈ D) : 1 ≤ ‖z-pole‖ := by
    have hy : z.im < S.f s z.re := hz
    have hheight := (abs_le.mp (height_abs_bound S hB hs.le z.re)).2
    have hab := neg_abs_le (z-pole).im
    have him := Complex.abs_im_le_norm (z-pole)
    change -|z.im - (B+s+1)| ≤ z.im - (B+s+1) at hab
    change |z.im - (B+s+1)| ≤ ‖z-pole‖ at him
    linarith
  have hl {z} (hz : z ∈ D) : 0 ≤ l z := Real.log_nonneg (hd hz)
  let ε := witness S s c / (2 + l c)
  have hε : 0 < ε := div_pos hv (by linarith [hl hc])
  have hec : ε + ε * l c < witness S s c := by
    have he : ε * (2 + l c) = witness S s c := div_mul_cancel₀ _ (by linarith [hl hc])
    linarith
  let R := Real.exp (M / ε)
  let K := insert c (closedBall pole R ∩ {z | ε ≤ b z})
  have hK : IsCompact K := ((isCompact_closedBall pole R).inter_right
    (isClosed_le continuous_const hbc)).insert c
  have hsub : K ⊆ D := by
    rintro z (rfl | ⟨_, hz⟩)
    · exact hc
    · by_contra hn
      have hh : b z = 0 := hout z hn
      change ε ≤ b z at hz
      linarith
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨U, hU, hconn, hbd, hC, hKU, hcl, lift⟩ :=
    exists_inner_dirichlet_domain (graph_lipschitz S hL hs.le).continuous hK
      ⟨c, mem_insert _ _⟩ hsub
  have htip : c ∈ U := hKU (mem_insert _ _)
  obtain ⟨a, hac, ha, haB⟩ := lift (S.p 0) (S.pressure 0 le_rfl).1.continuousOn
  obtain ⟨H, hHc, hH, hHB⟩ := lift b hbc.continuousOn
  let Ω := releaseTestOfLifts S hs.le hU hconn hbd hC htip hcl hac ha haB hHc hH hHB
  have hnz (z : ℂ) (hz : z ∈ closure U) : z-pole ≠ 0 := by
    have h := hd (hcl hz)
    intro he
    rw [he, norm_zero] at h
    linarith
  have hcL : ContinuousOn l (closure U) :=
    (continuous_norm.comp (continuous_id.sub continuous_const)).continuousOn.log
      (fun z hz => norm_ne_zero_iff.mpr (hnz z hz))
  have hhL : HarmonicOnNhd l U := by
    intro z hz
    exact AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z - pole) (by fun_prop)
      (hnz z (subset_closure hz))
  let majorant := fun z => ε + ε*l z
  have hmajor : ∀ z ∈ frontier U, H z ≤ majorant z := by
    intro z hz
    rw [show H z = b z from hHB hz]
    have hnon := hl (hcl (frontier_subset_closure hz))
    change b z ≤ ε + ε*l z
    by_cases hball : z ∈ closedBall pole R
    · have hsmall : b z < ε := by
        by_contra! h
        have hmem : z ∈ U := hKU (mem_insert_of_mem _ ⟨hball,h⟩)
        exact (hU.frontier_eq ▸ hz).2 hmem
      linarith [mul_nonneg hε.le hnon]
    · have hrad : R ≤ ‖z-pole‖ := by
        rw [mem_closedBall, dist_eq_norm] at hball
        exact (not_le.mp hball).le
      have hlog : M / ε ≤ l z := (Real.le_log_iff_exp_le (zero_lt_one.trans_le
        (hd (hcl (frontier_subset_closure hz))))).2 hrad
      have hbM : b z ≤ M := (hM z).2
      linarith [(div_le_iff₀ hε).mp hlog, mul_comm ε (l z)]
  have hm := boundedHarmonicComparison_of_harmonic hHc hH U hU hbd Subset.rfl majorant
    (continuousOn_const.add (hcL.const_mul ε))
    ((harmonicOnNhd_const ε).add (hhL.const_smul (c := ε))) hmajor c htip
  change H c ≤ ε + ε*l c at hm
  have hnum : Ω.q c < s * Ω.a c := by
    change H c + s*a c - witness S s c < s * a c
    linarith
  have hq := release_test_q_nonneg Ω Ω.tip
  have hden : 0 < Ω.a c := pos_of_mul_pos_right (hq.trans_lt hnum) hs.le
  exact ⟨Ω, hden, (div_lt_iff₀ hden).mpr hnum⟩

end Muskat.Proof
