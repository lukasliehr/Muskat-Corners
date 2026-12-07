module

public import Muskat.Two.FlatTransmission

@[expose] public section

/-! Linearity, local energy estimates, and uniqueness for normalized
transmission solutions with the same affine part at infinity. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem WeakSpatialGradient.sub {u v : ℂ → ℝ} {D E : ℂ → ℂ}
    (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v E) :
    WeakSpatialGradient (u-v) (D-E) := by
  refine ⟨fun K hK => ⟨(hu.1 K hK).1.sub (hv.1 K hK).1,(hu.1 K hK).2.sub (hv.1 K hK).2⟩,?_⟩
  intro φ hφ
  have he (f g : ℂ → ℝ) (hf : ∀ K : Set ℂ, IsCompact K → MemLp f 2 (volume.restrict K))
      (hg : ∀ K : Set ℂ, IsCompact K → MemLp g 2 (volume.restrict K)) {t : ℂ → ℝ} (ht : IsTestOn univ t) :
      (∫ z, (f z-g z)*t z) = (∫ z,f z*t z)-(∫ z,g z*t z) := by
    simp only [sub_mul]
    exact integral_sub ((locallyIntegrable_of_compact_memLp hf).integrable_smul_right_of_hasCompactSupport ht.1.continuous ht.2.1)
      ((locallyIntegrable_of_compact_memLp hg).integrable_smul_right_of_hasCompactSupport ht.1.continuous ht.2.1)
  have he' (A : ℂ →L[ℝ] ℝ) (e : ℂ) (h : (∫ z,u z*spatialD e φ z) = -(∫ z,A (D z)*φ z))
      (h' : (∫ z,v z*spatialD e φ z) = -(∫ z,A (E z)*φ z)) :
      (∫ z,(u-v) z*spatialD e φ z) = -(∫ z,A ((D-E) z)*φ z) := by
    simp only [Pi.sub_apply,map_sub,he u v (fun K hK => (hu.1 K hK).1) (fun K hK => (hv.1 K hK).1) (spatialD_test hφ e),
      he (fun z => A (D z)) (fun z => A (E z)) (fun K hK => (hu.1 K hK).2.continuousLinearMap_comp A)
        (fun K hK => (hv.1 K hK).2.continuousLinearMap_comp A) hφ,h,h']
    ring
  exact ⟨he' Complex.reCLM 1 (hu.2 φ hφ).1 (hv.2 φ hφ).1,he' Complex.imCLM Complex.I (hu.2 φ hφ).2 (hv.2 φ hφ).2⟩

theorem WeakSpatialGradient.sub_const {u : ℂ → ℝ} {D : ℂ → ℂ} (h : WeakSpatialGradient u D) (m : ℝ) :
    WeakSpatialGradient (fun z => u z-m) D := by simpa only [div_one,inv_one,one_smul] using h.normalize m 1

theorem integral_inner_memLp {μ : Measure ℂ} {f g : ℂ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun z => inner ℝ (f z) (g z)) μ := by
  apply (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z h h' using congrArg₂ (inner ℝ) h h'

theorem ConductiveGradient.sub {m : ℂ → ℝ} {D E : ℂ → ℂ} (hD : ConductiveGradient m D) (hE : ConductiveGradient m E)
    (hd : ∀ K : Set ℂ, IsCompact K → MemLp D 2 (volume.restrict K))
    (he : ∀ K : Set ℂ, IsCompact K → MemLp E 2 (volume.restrict K))
    (hm : Measurable m) {M : ℝ} (hb : ∀ z, |m z| ≤ M) : ConductiveGradient m (D-E) := by
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hi {G : ℂ → ℂ} (hg : MemLp G 2 (volume.restrict K)) : Integrable (fun z => m z*fderiv ℝ φ z (G z)) := by
    have hg' : MemLp (fun z => m z • G z) 2 (volume.restrict K) := (memLp_top_of_bound hm.aestronglyMeasurable M (.of_forall hb)).smul hg
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    obtain ⟨B,hB⟩ := hK.exists_bound_of_continuousOn (gradTest_continuous hφ).continuousOn
    have ht : MemLp (gradTest φ) 2 (volume.restrict K) := MemLp.of_bound (gradTest_continuous hφ).aestronglyMeasurable B
      (by filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz using hB z hz)
    have h₀ : IntegrableOn (fun z => inner ℝ (gradTest φ z) (m z • G z)) K := integral_inner_memLp ht hg'
    have hId (z : ℂ) : m z*fderiv ℝ φ z (G z) = inner ℝ (gradTest φ z) (m z • G z) := by
      rw [real_inner_smul_right]; congr 1; rw [real_inner_comm,inner_gradTest]
    simp_rw [hId]
    exact (integrable_indicator_iff hK.measurableSet).mpr h₀ |>.congr (.of_forall fun z => by
      by_cases hz : z ∈ K
      · simp [hz]
      · rw [indicator_of_notMem hz]
        change 0 = inner ℝ (gradTest φ z) (m z • G z)
        rw [← hId,fderiv_of_notMem_tsupport ℝ hz]; simp)
  simp only [Pi.sub_apply,map_sub,mul_sub,integral_sub (hi (hd _ hK)) (hi (he _ hK)),hD φ hφ,hE φ hφ,sub_self]

theorem norm_sub_sq_le (x y : ℂ) : ‖x-y‖^2 ≤ 2*‖x‖^2+2*‖y‖^2 := by
  have h := (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mpr (norm_sub_le x y)
  nlinarith [sq_nonneg (‖x‖-‖y‖)]

theorem diskEnergy_sub_le {D E : ℂ → ℂ} (x : ℂ) (R : ℝ) (hd : MemLp D 2 (volume.restrict (closedBall x R)))
    (he : MemLp E 2 (volume.restrict (closedBall x R))) :
    diskEnergy (D-E) x R ≤ 2*diskEnergy D x R+2*diskEnergy E x R := by
  let K := closedBall x R
  unfold diskEnergy
  rw [← integral_const_mul,← integral_const_mul,← integral_add ((local_energy_integrable hd).const_mul _) ((local_energy_integrable he).const_mul _)]
  apply setIntegral_mono_on (local_energy_integrable (hd.sub he))
    (((local_energy_integrable hd).const_mul _).add ((local_energy_integrable he).const_mul _)) measurableSet_closedBall
  intro z _
  simpa only [energyDensity_norm,Pi.sub_apply,Pi.add_apply] using norm_sub_sq_le (D z) (E z)

theorem scalar_unique_affine {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hb : ∀ x, |g x| ≤ B)
    {l h : ℝ} (hl : 0 < l) (hh : 0 < h) {u v : ℂ → ℝ} {D E F : ℂ → ℂ}
    (cu : Continuous u) (cv : Continuous v) (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v E)
    (hD : ConductiveGradient (phaseValue g l h) D) (hE : ConductiveGradient (phaseValue g l h) E)
    (hf : ∀ K : Set ℂ, IsCompact K → MemLp F 2 (volume.restrict K))
    {a C P : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hC : 0 ≤ C) (hP : 0 ≤ P)
    (h₁ : ∀ R ≥ 1, diskEnergy (D-F) 0 R ≤ C*R^(2*a))
    (h₂ : ∀ R ≥ 1, diskEnergy (E-F) 0 R ≤ P*R^(2*a)) :
    (∀ z, u z-v z = u 0-v 0) ∧ D =ᵐ[volume] E := by
  have hpos := lt_min hl hh
  have hbound := phase_range g l h
  have hab (z) : |phaseValue g l h z| ≤ max l h := by rw [abs_of_pos (hpos.trans_le (hbound z).1)]; exact (hbound z).2
  have hcc := hD.sub hE (fun K hK => (hu.1 K hK).2) (fun K hK => (hv.1 K hK).2) (measurable_phase hg l h) hab
  have HD := hu.sub hv
  obtain ⟨⟨w,hw⟩,hg₀⟩ := flatTransmission hg hb hl hh HD hcc ha ha' (C := 2*C+2*P) (by positivity) (by
    intro R hR
    let K := closedBall (0:ℂ) R
    let hK := isCompact_closedBall (0:ℂ) R
    have hh := diskEnergy_sub_le 0 R (((hu.1 K hK).2).sub (hf K hK)) (((hv.1 K hK).2).sub (hf K hK))
    rw [sub_sub_sub_cancel_right] at hh
    exact hh.trans ((add_le_add (mul_le_mul_of_nonneg_left (h₁ R hR) (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left (h₂ R hR) (by norm_num : (0:ℝ) ≤ 2))).trans_eq (by ring)))
  have eqf := Measure.eq_of_ae_eq (g := fun _ => w) hw (cu.sub cv) continuous_const
  exact ⟨fun z => (congrFun eqf z).trans (congrFun eqf 0).symm,hg₀.mono fun z hz => sub_eq_zero.mp hz⟩

end Muskat.Two
