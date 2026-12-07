import Muskat.Two.AnnularEnergy

/-! Scale-uniform contraction of the Dirichlet energy of homogeneous planar
transmission solutions. The cutoff varies only on the annulus. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace Muskat.Two

def energyDensity (D : ℂ → ℂ) (z : ℂ) := (D z).re^2+(D z).im^2

def diskEnergy (D : ℂ → ℂ) (c : ℂ) (r : ℝ) := ∫ z in closedBall c r, energyDensity D z

theorem energyDensity_nonneg (D : ℂ → ℂ) (z : ℂ) : 0 ≤ energyDensity D z := add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem local_energy_integrable {D : ℂ → ℂ} {K : Set ℂ} (h : MemLp D 2 (volume.restrict K)) :
    IntegrableOn (energyDensity D) K :=
  (h.continuousLinearMap_comp Complex.reCLM).integrable_sq.add (h.continuousLinearMap_comp Complex.imCLM).integrable_sq

theorem diskEnergy_mono {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D) (c : ℂ) {r R : ℝ} (h : r ≤ R) :
    diskEnergy D c r ≤ diskEnergy D c R :=
  setIntegral_mono_set (local_energy_integrable (hw.1 _ (isCompact_closedBall _ _)).2)
    (.of_forall (energyDensity_nonneg D)) (.of_forall (closedBall_subset_closedBall h))

private def cutoffBase : ContDiffBump (0:ℂ) := ⟨1,2,by norm_num,by norm_num⟩

private def diskCut (c : ℂ) (r : ℝ) (z : ℂ) := cutoffBase (r⁻¹ • (z-c))

private theorem diskCut_test (c : ℂ) {r : ℝ} (hr : 0 < r) : IsTestOn univ (diskCut c r) := by
  let e := (Homeomorph.addRight (-c)).trans (Homeomorph.smul (Units.mk0 r⁻¹ (inv_ne_zero hr.ne')))
  have he : diskCut c r = (cutoffBase : ℂ → ℝ) ∘ e := rfl
  exact ⟨cutoffBase.contDiff.comp ((contDiff_const (c := r⁻¹)).smul (contDiff_id.sub contDiff_const)),
    he ▸ cutoffBase.hasCompactSupport.comp_homeomorph e,subset_univ _⟩

private theorem diskCut_one (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ closedBall c r) :
    diskCut c r z = 1 := by
  apply cutoffBase.one_of_mem_closedBall
  change dist (r⁻¹ • (z-c)) 0 ≤ 1
  rw [dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_le_one hr]
  exact mem_closedBall_iff_norm.mp hz

private theorem diskCut_support (c : ℂ) {r : ℝ} (hr : 0 < r) :
    tsupport (diskCut c r) ⊆ closedBall c (2*r) := by
  apply closure_minimal _ isClosed_closedBall
  intro z hz
  have hh : r⁻¹ • (z-c) ∈ Function.support (cutoffBase : ℂ → ℝ) := hz
  rw [cutoffBase.support_eq] at hh
  have hnorm := mem_ball_zero_iff.mp hh
  change ‖r⁻¹ • (z-c)‖ < 2 at hnorm
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_lt_iff₀ hr] at hnorm
  exact mem_closedBall_iff_norm.mpr hnorm.le

private theorem diskCut_partial_bound :
    ∃ B > 0, ∀ c : ℂ, ∀ r > 0, ∀ e : ℂ, ‖e‖ = 1 → ∀ z, |spatialD e (diskCut c r) z| ≤ B/r := by
  obtain ⟨B,hB⟩ := (cutoffBase.hasCompactSupport.fderiv ℝ).exists_bound_of_continuous
    (cutoffBase.contDiff.continuous_fderiv (by decide : (1:WithTop ℕ∞) ≠ 0))
  refine ⟨|B|+1,by positivity,?_⟩
  intro c r hr e he z
  have hd := (cutoffBase.contDiff (n := 1)).differentiable (by decide) (r⁻¹ • (z-c))
  have hh := hd.hasFDerivAt.comp z (((hasFDerivAt_id z).sub_const c).const_smul r⁻¹)
  have heq : spatialD e (diskCut c r) z = r⁻¹*(fderiv ℝ (cutoffBase : ℂ → ℝ) (r⁻¹ • (z-c)) e) := by
    change fderiv ℝ ((cutoffBase : ℂ → ℝ) ∘ (r⁻¹ • fun z => id z-c)) z e = _
    rw [hh.fderiv]
    simp
  rw [heq,abs_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div]
  apply div_le_div_of_nonneg_right _ hr.le
  have h := (fderiv ℝ (cutoffBase : ℂ → ℝ) (r⁻¹ • (z-c))).le_opNorm e
  rw [he,mul_one] at h
  exact h.trans ((hB _).trans ((le_abs_self B).trans (by linarith)))

private theorem diskCut_partial_zero {c z e : ℂ} {R : ℝ} (hr : 0 < R)
    (hz : z ∈ tsupport (diskCut c R)) (h : z ∉ shell c R) : spatialD e (diskCut c R) z = 0 := by
  have hZ := mem_closedBall_iff_norm.mp (diskCut_support c hr hz)
  have hlt : ‖z-c‖ < R := lt_of_not_ge (fun hh => h ⟨hh,hZ⟩)
  have hh : diskCut c R =ᶠ[𝓝 z] fun _ => 1 := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr hlt)] with y hy using diskCut_one c hr (ball_subset_closedBall hy)
  rw [spatialD,hh.fderiv_eq]; simp

private theorem shell_energy {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ z in shell c R, energyDensity D z) = diskEnergy D c (2*R)-diskEnergy D c R := by
  have he : shell c R = closedBall c (2*R) \ ball c R := by
    ext z
    simp only [shell,mem_setOf_eq,mem_Icc,Set.mem_sdiff,mem_closedBall_iff_norm,mem_ball_iff_norm,not_lt]
    exact and_comm
  have hs : ball c R ⊆ closedBall c (2*R) := ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
  have hi := local_energy_integrable (hw.1 (closedBall c (2*R)) (isCompact_closedBall _ _)).2
  have hz : ∀ᵐ z : ℂ, dist z c ≠ R := by
    simpa [ae_iff,Metric.sphere] using Measure.addHaar_sphere (volume : Measure ℂ) c R
  have hset : ball c R =ᵐ[volume] closedBall c R := by
    filter_upwards [hz] with z h
    exact propext (lt_iff_le_and_ne.trans (and_iff_left h))
  rw [he,setIntegral_sdiff measurableSet_ball hi hs,setIntegral_congr_set hset]
  rfl

/-- The disk energy is controlled by the annular value error for every
subtracted constant. This form also gives compactness from local sup bounds. -/
theorem caccioppoli_shell {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ B > 0, ∀ {w : ℂ → ℝ} {D : ℂ → ℂ} {c : ℂ → ℝ},
      WeakSpatialGradient w D → ConductiveGradient c D → Measurable c → (∀ z, l ≤ c z ∧ c z ≤ M) →
      ∀ p : ℂ, ∀ R > 0, ∀ m : ℝ, l*diskEnergy D p R ≤ 8*M*(B/R)^2*∫ z in shell p R,(w z-m)^2 := by
  obtain ⟨B,hB,hCut⟩ := diskCut_partial_bound
  refine ⟨B,hB,?_⟩
  intro w D c hw hc hcm hcoeff p R hR m
  let η := diskCut p R
  let K := tsupport η
  let A := shell p R
  let H := energyDensity D
  let V (z : ℂ) := (w z-m)^2
  have ha := shell_compact p R
  have ht := diskCut_test p hR
  have hK : IsCompact K := ht.2.1
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hE := local_energy_integrable (hw.1 K hK).2
  have hbound := caccioppoli hw hc hcm hl hcoeff ht m
  have hsub : closedBall p R ⊆ K := by
    intro z hz
    exact subset_tsupport _ (show η z ≠ 0 from (diskCut_one p hR hz).trans_ne one_ne_zero)
  have hweighted : IntegrableOn (fun z => η z^2*H z) K := by
    have hh := (compact_memLp_top_continuous (ht.1.continuous.pow 2) hK)
    exact ((memLp_one_iff_integrable.mpr hE).mul' hh : MemLp _ 1 (volume.restrict K)).integrable (by norm_num)
  have hleft : diskEnergy D p R ≤ ∫ z in K, η z^2*H z := by
    apply le_trans _ (setIntegral_mono_set hweighted (.of_forall fun z => mul_nonneg (sq_nonneg _) (energyDensity_nonneg _ _))
      (.of_forall hsub))
    apply le_of_eq (setIntegral_congr_fun measurableSet_closedBall ?_)
    intro z hz
    change H z = η z^2*H z
    rw [show η z = 1 from diskCut_one p hR hz,one_pow,one_mul]
  have hVar {K : Set ℂ} (hK : IsCompact K) : IntegrableOn V K := by
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ((hw.1 K hK).1.sub (memLp_const m)).integrable_sq
  let G (z : ℂ) := (spatialD 1 η z)^2+(spatialD Complex.I η z)^2
  have hG : Continuous G := ((spatialD_test ht 1).1.continuous.pow 2).add ((spatialD_test ht Complex.I).1.continuous.pow 2)
  have hi : IntegrableOn (fun z => V z*G z) K := by
    have hh := (memLp_one_iff_integrable.mpr (hVar hK)).mul' (compact_memLp_top_continuous hG hK) (r := 1)
    change Integrable (fun z => V z*G z) (volume.restrict K)
    simpa only [mul_comm (G _)] using hh.integrable (by norm_num)
  have hIV : Integrable (A.indicator V) := (hVar ha).integrable_indicator ha.measurableSet
  have hright : (∫ z in K, V z*G z) ≤ (2*(B/R)^2)*(∫ z in A,V z) := by
    rw [← integral_indicator ha.measurableSet,← integral_const_mul]
    apply le_trans _ (setIntegral_le_integral (s := K) (hIV.const_mul (2*(B/R)^2)) (.of_forall fun z => mul_nonneg
      (by positivity) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)))
    apply setIntegral_mono_on hi (hIV.integrableOn.const_mul _) hK.measurableSet
    intro z hz
    by_cases h : z ∈ A
    · rw [indicator_of_mem h,mul_comm (V z)]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h₁ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ B/R)).mpr (hCut p R hR 1 norm_one z)
      have h₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ B/R)).mpr (hCut p R hR Complex.I Complex.norm_I z)
      dsimp only [G,η]; rw [sq_abs] at h₁ h₂; linarith
    · rw [indicator_of_notMem h]
      simp only [G,show spatialD 1 η z = 0 from diskCut_partial_zero hR hz h,
        show spatialD Complex.I η z = 0 from diskCut_partial_zero hR hz h,zero_pow (by decide : 2 ≠ 0),zero_add,mul_zero,le_refl]
  change l*(∫ z in K,η z^2*H z) ≤ 4*M*(∫ z in K,V z*G z) at hbound
  apply (mul_le_mul_of_nonneg_left hleft hl.le).trans (hbound.trans ?_)
  exact (mul_le_mul_of_nonneg_left hright (by positivity : 0 ≤ 4*M)).trans_eq (by dsimp only [V,A]; ring)

/-- The factor θ is uniform in the center, radius, field and solution. -/
theorem dyadic_energy_contraction {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ θ ∈ Ioo (0:ℝ) 1, ∀ {w : ℂ → ℝ} {D : ℂ → ℂ} {c : ℂ → ℝ},
      WeakSpatialGradient w D → ConductiveGradient c D → Measurable c → (∀ z, l ≤ c z ∧ c z ≤ M) →
      ∀ p : ℂ, ∀ R > 0, diskEnergy D p R ≤ θ*diskEnergy D p (2*R) := by
  obtain ⟨Q,hQ,hPoin⟩ := annularPoincare
  obtain ⟨B,hB,hCut⟩ := caccioppoli_shell hl hM
  let C := 8*M*B^2*Q
  have hp : 0 < C := by dsimp [C]; positivity
  let θ := C/(C+l)
  have hp' : 0 < C+l := add_pos hp hl
  refine ⟨θ,⟨div_pos hp hp',(div_lt_one hp').mpr (lt_add_of_pos_right _ hl)⟩,?_⟩
  intro w D c hw hc hcm hcoeff p R hR
  let A := shell p R
  let m := (∫ z in A,w z)/volume.real A
  have h := hCut hw hc hcm hcoeff p R hR m
  have hh := hPoin hw p R hR
  change (∫ z in A,(w z-m)^2) ≤ Q*R^2*∫ z in A,energyDensity D z at hh
  have he := h.trans (mul_le_mul_of_nonneg_left hh (by positivity))
  rw [show 8*M*(B/R)^2*(Q*R^2*∫ z in A,energyDensity D z) = C*(∫ z in A,energyDensity D z) by
    dsimp [C]; field_simp [hR.ne'],shell_energy hw p hR] at he
  change diskEnergy D p R ≤ C/(C+l)*diskEnergy D p (2*R)
  rw [div_mul_eq_mul_div,le_div_iff₀ hp']
  linarith

end Muskat.Two
