module

public import Muskat.Two.WeakGradientLimit
public import Muskat.Two.WeightedTest

@[expose] public section

/-! Compactness and passage through a moving, two-valued conductivity. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

theorem lp_vec_dist_sq {μ : Measure ℂ} {f g : ℂ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g)^2 = ∫ z, ‖f z-g z‖^2 ∂μ := by
  rw [dist_eq_norm,← MemLp.toLp_sub]
  exact lp_vec_norm_sq (hf.sub hg)

theorem WeakLocally.pair_strong {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (hw : WeakLocally D G)
    {K : Set ℂ} (hK : IsCompact K) (hD : ∀ n, MemLp (D n) 2 (volume.restrict K))
    {C : ℝ} (hC : ∀ n, (∫ z in K, ‖D n z‖^2) ≤ C)
    {v : ℕ → ℂ → ℂ} {V : ℂ → ℂ} (hv : ∀ n, MemLp (v n) 2 (volume.restrict K))
    (hV : MemLp V 2 (volume.restrict K))
    (hlim : Tendsto (fun n => ∫ z in K, ‖v n z-V z‖^2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z in K, inner ℝ (D n z) (v n z)) atTop (𝓝 (∫ z in K, inner ℝ (G z) (V z))) := by
  let μ := (volume : Measure ℂ).restrict K
  let X (n) := (hD n).toLp (D n)
  let Y := (hw K hK).1.toLp G
  have hh : WeakTends X Y := by
    intro g
    have H := (hw K hK).2 (g : ℂ → ℂ) (Lp.memLp g)
    have h₁ (n) := lp_vec_inner (hD n) (Lp.memLp g)
    have h₂ := lp_vec_inner (hw K hK).1 (Lp.memLp g)
    simp only [Lp.toLp_coeFn] at h₁ h₂
    change Tendsto (fun n => inner ℝ ((hD n).toLp _) g) _ (𝓝 (inner ℝ ((hw K hK).1.toLp _) g))
    simp only [h₁,h₂]
    exact H
  have ht : Tendsto (fun n => (hv n).toLp (v n)) atTop (𝓝 (hV.toLp V)) := by
    have hs := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
    apply tendsto_iff_dist_tendsto_zero.mpr
    simpa only [Function.comp_def,← lp_vec_dist_sq (hv _) hV,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hs
  have hb (n) : ‖X n‖ ≤ Real.sqrt C := by
    have h := Real.sqrt_le_sqrt (hC n)
    simpa only [← lp_vec_norm_sq (hD n),Real.sqrt_sq (norm_nonneg _),X] using h
  simpa only [X,Y,lp_vec_inner] using hh.pair_strong ht hb

theorem locallyUniform_square_test {u : ℕ → ℂ → ℝ} {w : ℂ → ℝ} (hu : ∀ n, Continuous (u n))
    (hw : Continuous w) (hlim : TendstoLocallyUniformly u w atTop) {K : Set ℂ} (hK : IsCompact K) :
    SquareLimit (volume.restrict K) u w := by
  have h := tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K hK
  refine ⟨fun n => compact_memLp_of_continuous (hu n) hK,compact_memLp_of_continuous hw hK,?_⟩
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict K)
    (F := fun n x => (u n x-w x)^2) (f := fun _ => 0) (fun _ => (1:ℝ))
    (.of_forall fun n => (((hu n).sub hw).pow 2).aestronglyMeasurable) (by
      filter_upwards [Metric.tendstoUniformlyOn_iff.mp h 1 zero_lt_one] with n hn
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz
      have hh := hn z hz
      rw [dist_comm,Real.dist_eq] at hh
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      have hs := mul_self_le_mul_self (abs_nonneg _) hh.le
      nlinarith [sq_abs (u n z-w z)])
    (integrable_const _) (by
      filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz
      simpa only [sub_self,zero_pow (by decide : (2:ℕ)≠0)] using ((h.tendsto_at hz).sub_const (w z)).pow 2)
  simpa only [integral_zero] using hh

def gradTest (φ : ℂ → ℝ) (z : ℂ) : ℂ := ⟨spatialD 1 φ z,spatialD Complex.I φ z⟩

theorem gradTest_continuous {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) : Continuous (gradTest φ) :=
  Complex.equivRealProdCLM.symm.continuous.comp ((spatialD_test hφ 1).1.continuous.prodMk
    (spatialD_test hφ Complex.I).1.continuous)

theorem inner_gradTest (φ : ℂ → ℝ) (z v : ℂ) :
    inner ℝ v (gradTest φ z) = fderiv ℝ φ z v := by
  have he : v.re • (1:ℂ)+v.im • Complex.I = v := by simp [Complex.real_smul]
  calc
    _ = v.re*spatialD 1 φ z+v.im*spatialD Complex.I φ z := by simp [Complex.inner,Complex.mul_re,gradTest]; ring
    _ = fderiv ℝ φ z (v.re • 1 + v.im • Complex.I) := by simp only [map_add,map_smul,smul_eq_mul,spatialD]
    _ = _ := congrArg _ he

/-- Weak limits of energies against the gradients of fixed tests pass to the
limit for any uniformly bounded sequence of strongly measurable conductivities
converging almost everywhere. -/
theorem ConductiveGradient.limit {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {c : ℕ → ℂ → ℝ} {m : ℂ → ℝ}
    (hD : ∀ n K, IsCompact K → MemLp (D n) 2 (volume.restrict K))
    (hB : ∀ K, IsCompact K → ∃ M : ℝ, ∀ n, (∫ z in K, ‖D n z‖^2) ≤ M)
    (hconv : WeakLocally D G) (hc : ∀ n, ConductiveGradient (c n) (D n))
    (hmeas : ∀ n, Measurable (c n)) (hm : Measurable m) {C : ℝ} (hbound : ∀ n z, |c n z| ≤ C)
    (hlim : ∀ᵐ z : ℂ, Tendsto (fun n => c n z) atTop (𝓝 (m z))) : ConductiveGradient m G := by
  intro φ hφ
  let K := tsupport φ
  let μ := (volume : Measure ℂ).restrict K
  have hK : IsCompact K := hφ.2.1
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let A := gradTest φ
  have hA := gradTest_continuous hφ
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbound 0 0)
  have hcM : ∀ᵐ z : ℂ, |m z| ≤ C := hlim.mono fun z hz => le_of_tendsto hz.abs (.of_forall fun n => hbound n z)
  obtain ⟨B₀,hB₀⟩ := hK.exists_bound_of_continuousOn hA.continuousOn
  let B := |B₀|+1
  have hBpos : 0 < B := by dsimp [B]; positivity
  have hB' (z) (hz : z ∈ K) : ‖A z‖ ≤ B := (hB₀ z hz).trans ((le_abs_self B₀).trans (by dsimp [B]; linarith))
  have hmem {v : ℂ → ℝ} (hv : Measurable v) (hb : ∀ᵐ z ∂μ, |v z| ≤ C) :
      MemLp (fun z => v z • A z) 2 μ := by
    apply MemLp.of_bound (hv.aestronglyMeasurable.smul hA.aestronglyMeasurable) (C*B)
    filter_upwards [hb,self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz hk
    change ‖v z • A z‖ ≤ _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul hz (hB' z hk) (norm_nonneg _) hC
  have hE := hconv.pair_strong hK (fun n => hD n K hK)
    (fun n => (hB K hK).choose_spec n) (v := fun n z => c n z • A z) (V := fun z => m z • A z)
    (fun n => hmem (hmeas n) (.of_forall (hbound n))) (hmem hm (ae_restrict_of_ae hcM)) (by
      have hh := tendsto_integral_of_dominated_convergence (μ := μ)
        (F := fun n z => ‖c n z • A z-m z • A z‖^2) (f := fun _ => (0:ℝ)) (fun _ => (2*C*B)^2)
        (fun n => ((((hmeas n).smul hA.measurable).sub (hm.smul hA.measurable)).norm.pow_const 2).aestronglyMeasurable)
        (integrable_const _) (fun n => by
          filter_upwards [ae_restrict_of_ae (s := K) hcM,self_mem_ae_restrict (μ := volume) hK.measurableSet] with z hz hk
          have h := norm_sub_le (c n z • A z) (m z • A z)
          simp only [norm_smul,Real.norm_eq_abs] at h
          have he : ‖c n z • A z-m z • A z‖ ≤ 2*C*B := by
            nlinarith [mul_le_mul (hbound n z) (hB' z hk) (norm_nonneg _) hC,
              mul_le_mul hz (hB' z hk) (norm_nonneg _) hC]
          rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
          exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr he)
        (by
          filter_upwards [ae_restrict_of_ae (s := K) hlim] with z hz
          simpa only [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
            (((hz.smul_const (A z)).sub_const (m z • A z)).norm.pow 2))
      simpa only [integral_zero] using hh)
  have he (v : ℂ → ℂ) (a : ℂ → ℝ) :
      (∫ z in K, inner ℝ (v z) (a z • A z)) = ∫ z,a z*fderiv ℝ φ z (v z) := by
    simp only [real_inner_smul_right,A,inner_gradTest]
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro z hz
    rw [fderiv_of_notMem_tsupport ℝ hz,zero_apply,mul_zero]
  simp only [he,hc _ φ hφ] at hE
  exact tendsto_nhds_unique hE tendsto_const_nhds

/-- Passing both components of the weak derivative to the limit requires
locally uniform convergence of the representatives and only weak local L²
convergence of their gradients. -/
theorem weakGradient_limit {u : ℕ → ℂ → ℝ} {w : ℂ → ℝ} {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hu : ∀ n, Continuous (u n)) (hw : Continuous w) (hlim : TendstoLocallyUniformly u w atTop)
    (hgrad : ∀ n, WeakSpatialGradient (u n) (D n)) (hconv : WeakLocally D G) :
    WeakSpatialGradient w G := by
  refine ⟨fun K hK => ⟨compact_memLp_of_continuous hw hK,(hconv K hK).1⟩,?_⟩
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  let μ := (volume : Measure ℂ).restrict K
  have hl := locallyUniform_square_test hu hw hlim hK
  have hleft (e : ℂ) : Tendsto (fun n => ∫ z,u n z*spatialD e φ z) atTop (𝓝 (∫ z,w z*spatialD e φ z)) := by
    have hD := compact_memLp_of_continuous (spatialD_test hφ e).1.continuous hK
    have h := local_square_pair_tendsto hl.seq_mem (fun _ => hD) hl.lim_mem hD hl.tendsto (by simp)
    have he (f : ℂ → ℝ) : (∫ z in K,f z*spatialD e φ z) = ∫ z,f z*spatialD e φ z :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by
        rw [image_eq_zero_of_notMem_tsupport (fun hh => hz (spatialD_tsupport_subset e φ hh)),mul_zero]
    simpa only [he] using h
  have hright (e : ℂ) : Tendsto (fun n => ∫ z, inner ℝ (D n z) e *φ z) atTop (𝓝 (∫ z, inner ℝ (G z) e*φ z)) := by
    let ψ (z : ℂ) := φ z • e
    have hm : MemLp ψ 2 μ := (hφ.1.continuous.smul (continuous_const (y := e))).memLp_of_hasCompactSupport
      (μ := μ) (p := 2) (hφ.2.1.comp_left (g := fun r : ℝ => r • e) (zero_smul _ _))
    have h := (hconv K hK).2 ψ hm
    have he (v : ℂ → ℂ) : (∫ z in K,inner ℝ (v z) (ψ z)) = ∫ z,inner ℝ (v z) e *φ z := by
      simp only [ψ,real_inner_smul_right,mul_comm (φ _) _]
      exact setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => by rw [image_eq_zero_of_notMem_tsupport hz,mul_zero]
    simpa only [he] using h
  constructor
  · have hh := (hright 1).neg
    simp only [Complex.inner,one_mul,Complex.conj_re] at hh
    exact tendsto_nhds_unique (hleft 1) (hh.congr fun n => ((hgrad n).2 φ hφ).1.symm)
  · have hh := hright Complex.I
    simp [Complex.inner,Complex.mul_re] at hh
    exact tendsto_nhds_unique (hleft Complex.I) (hh.neg.congr fun n => ((hgrad n).2 φ hφ).2.symm)

theorem ae_phaseValue_tendsto {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hg : Continuous g)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (a b : ℝ) :
    ∀ᵐ z : ℂ, Tendsto (fun n => phaseValue (f n) a b z) atTop (𝓝 (phaseValue g a b z)) := by
  have hn : ∀ᵐ z : ℂ, z.im ≠ g z.re := by simpa [ae_iff] using volume_graph_zero hg.measurable
  filter_upwards [hn] with z hz
  apply tendsto_const_nhds.congr'
  rcases lt_or_gt_of_ne hz with h | h
  · filter_upwards [(hlim z.re).eventually_const_lt h] with n hh
    simp [phaseValue,h,hh]
  · filter_upwards [(hlim z.re).eventually_lt_const h] with n hh
    simp [phaseValue,h.not_gt,hh.not_gt]

end Muskat.Two
