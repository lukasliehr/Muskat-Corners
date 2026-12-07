module

public import Muskat.Two.FlatBlowdown

@[expose] public section

/-! Liouville rigidity at the flat end of a bounded graph. The conclusion
includes uniqueness of the weak gradient as a locally square-integrable field. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

theorem energyDensity_norm (D : ℂ → ℂ) (z : ℂ) : energyDensity D z = ‖D z‖^2 := by
  rw [Complex.sq_norm]; simp only [energyDensity,Complex.normSq_apply,pow_two]

theorem diskEnergy_conjugate {v : ℂ → ℝ} {D : ℂ → ℂ} {m : ℂ → ℝ}
    (hV : WeakSpatialGradient v (conjugateGradient m D))
    (hD : ∀ K : Set ℂ, IsCompact K → MemLp D 2 (volume.restrict K))
    {M : ℝ} (hb : ∀ z, |m z| ≤ M) (x : ℂ) (R : ℝ) :
    diskEnergy (conjugateGradient m D) x R ≤ M^2*diskEnergy D x R := by
  let K := closedBall x R
  let hK := isCompact_closedBall x R
  unfold diskEnergy
  rw [← integral_const_mul]
  apply setIntegral_mono_on (local_energy_integrable (hV.1 _ hK).2)
    ((local_energy_integrable (hD K hK)).const_mul _) hK.measurableSet
  intro z _
  rw [energyDensity_norm,energyDensity_norm,conjugateGradient,norm_smul,norm_mul,Complex.norm_I,one_mul,
    Real.norm_eq_abs,mul_pow]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hb z))).mpr (hb z)) (sq_nonneg _)

theorem value_growth_of_energy {m : ℂ → ℝ} {u : ℂ → ℝ} {D : ℂ → ℂ} {l M : ℝ}
    (hl : 0 < l) (hM : 0 < M) (hu : Continuous u) (hU : WeakSpatialGradient u D)
    (hC : ConductiveGradient m D) (hm : Measurable m) (hb : ∀ z, l ≤ m z ∧ m z ≤ M)
    {C a : ℝ} (hC₀ : 0 ≤ C) (hE : ∀ R ≥ 1, diskEnergy D 0 R ≤ C*R^(2*a)) :
    ∃ B ≥ 0, ∀ R ≥ 1, ∀ z ∈ closedBall (0:ℂ) R, |u z-u 0| ≤ B*R^a := by
  obtain ⟨A,hA,α,hα,hrep⟩ := streamHolder hl hM
  have hh := hrep hU hC hm hb
  have eqU := Measure.eq_of_ae_eq hh.2.1 hh.1 hu
  let B := A*Real.sqrt C*5^a
  refine ⟨B,by dsimp only [B]; positivity,?_⟩
  intro R hR z hz
  have hp := zero_lt_one.trans_le hR
  have h := hh.2.2.2 0 R hp z hz 0 (mem_closedBall_self hp.le)
  rw [eqU] at h
  have hfac : (dist z 0/R)^α ≤ 1 := Real.rpow_le_one (by positivity)
    ((div_le_one hp).mpr (mem_closedBall.mp hz)) hα.le
  have hs := Real.sqrt_le_sqrt (hE (5*R) (by linarith))
  have heq : (5*R)^(2*a) = ((5*R)^a)^2 := by
    rw [mul_comm (2:ℝ) a,Real.rpow_mul (by positivity),Real.rpow_two]
  rw [heq,Real.sqrt_mul hC₀,Real.sqrt_sq (Real.rpow_nonneg (by positivity) _),Real.mul_rpow (by norm_num) hp.le] at hs
  calc
    _ ≤ A*(dist z 0/R)^α*Real.sqrt (diskEnergy D 0 (5*R)) := h
    _ ≤ A*1*(Real.sqrt C*(5^a*R^a)) := mul_le_mul (mul_le_mul_of_nonneg_left hfac hA.le) hs
      (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by dsimp only [B]; ring

theorem WeakSpatialGradient.zero_of_ae_const {u : ℂ → ℝ} {D : ℂ → ℂ}
    (hU : WeakSpatialGradient u D) {w : ℝ} (h : ∀ᵐ z : ℂ, u z = w) : ∀ᵐ z : ℂ, D z = 0 := by
  have hz (A : ℂ →L[ℝ] ℝ) (e : ℂ) (he : ∀ φ : ℂ → ℝ, IsTestOn univ φ →
      (∫ z, u z*spatialD e φ z) = -(∫ z,A (D z)*φ z)) : ∀ᵐ z : ℂ, A (D z) = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (locallyIntegrable_of_compact_memLp (fun K hK => (hU.1 K hK).2.continuousLinearMap_comp A))
    intro φ hφ hc
    let ht : IsTestOn univ φ := ⟨hφ,hc,subset_univ _⟩
    have H := he φ ht
    have heq : (∫ z,u z*spatialD e φ z) = w*∫ z,spatialD e φ z := by
      rw [← integral_const_mul]
      exact integral_congr_ae (h.mono fun z hz => congrArg (fun r => r*spatialD e φ z) hz)
    rw [heq,integral_partial_zero ht,mul_zero] at H
    simpa only [smul_eq_mul,mul_comm (φ _) (A _)] using neg_eq_zero.mp H.symm
  filter_upwards [hz Complex.reCLM 1 (fun φ hφ => (hU.2 φ hφ).1),
    hz Complex.imCLM Complex.I (fun φ hφ => (hU.2 φ hφ).2)] with z hx hy
  exact Complex.ext hx hy

/-- Entire weak solutions of the bounded-graph conductivity equation whose
disk Dirichlet energy grows as R^(2a), 0≤a<1, are constant almost everywhere. -/
theorem flatTransmission {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hb : ∀ x, |g x| ≤ B)
    {l h : ℝ} (hl : 0 < l) (hh : 0 < h) {u : ℂ → ℝ} {D : ℂ → ℂ}
    (hU : WeakSpatialGradient u D) (hC : ConductiveGradient (phaseValue g l h) D)
    {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hC₀ : 0 ≤ C)
    (hE : ∀ R ≥ 1, diskEnergy D 0 R ≤ C*R^(2*a)) :
    (∃ w : ℝ, ∀ᵐ z : ℂ, u z = w) ∧ ∀ᵐ z : ℂ, D z = 0 := by
  let m := phaseValue g l h
  let M := max l h
  let L := min l h
  have hM : 0 < M := hl.trans_le (le_max_left ..)
  have hL : 0 < L := lt_min hl hh
  have hbound := phase_range g l h
  have hm := measurable_phase hg l h
  obtain ⟨_,_,_,_,hrep⟩ := streamHolder hL hM
  have hw := hrep hU hC hm hbound
  let w := continuousRepresentative u
  obtain ⟨v,hv,hvG,hvC⟩ := conjugate_exists hU hC hm hL hbound
  have hab (z) : |m z| ≤ M := by rw [abs_of_pos (hL.trans_le (hbound z).1)]; exact (hbound z).2
  have hV (R : ℝ) (hR : 1 ≤ R) : diskEnergy (conjugateGradient m D) 0 R ≤ (M^2*C)*R^(2*a) :=
    (diskEnergy_conjugate hvG (fun K hK => (hU.1 K hK).2) hab 0 R).trans
      ((mul_le_mul_of_nonneg_left (hE R hR) (sq_nonneg M)).trans_eq (mul_assoc ..).symm)
  obtain ⟨P,hP,hp⟩ := value_growth_of_energy hL hM hw.1 hw.2.2.1 hC hm hbound hC₀ hE
  obtain ⟨Q,hQ,hq⟩ := value_growth_of_energy (inv_pos.mpr hM) (inv_pos.mpr hL) hv hvG hvC hm.inv
    (fun z => ⟨inv_anti₀ (hL.trans_le (hbound z).1) (hbound z).2,inv_anti₀ hL (hbound z).1⟩)
    (mul_nonneg (sq_nonneg _) hC₀) hV
  let W := fun z => w z-w 0
  let V := fun z => v z-v 0
  have hW : WeakSpatialGradient W D := by simpa only [div_one,inv_one,one_smul] using hw.2.2.1.normalize (w 0) 1
  have hV' : WeakSpatialGradient V (conjugateGradient m D) := by simpa only [div_one,inv_one,one_smul] using hvG.normalize (v 0) 1
  have van := sublinear_pair_zero hg hb hl hh (Continuous.sub hw.1 continuous_const) (hv.sub continuous_const)
    (u := W) (v := V) (by simp [W,V]) hW hV' hC hvC ha ha' (add_nonneg hP hQ) (fun R hR z hz =>
      (add_le_add (hp R hR z hz) (hq R hR z hz)).trans_eq (add_mul P Q (R^a)).symm)
  have hae : ∀ᵐ z : ℂ, u z = w 0 := hw.2.1.mono fun z hz => hz.symm.trans (sub_eq_zero.mp (van z).1)
  exact ⟨⟨w 0,hae⟩,hU.zero_of_ae_const hae⟩

end Muskat.Two
