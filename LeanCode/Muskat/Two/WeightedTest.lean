module

public import Muskat.Two.WeakEnergy

@[expose] public section

/-! Compact energy tests for a scalar divergence-form equation. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace Muskat.Two

/-- Strong square-integrable convergence with specified representatives.
Both endpoints are functions on the plane, so products can be tested locally. -/
structure SquareLimit (μ : Measure ℂ) (f : ℕ → ℂ → ℝ) (g : ℂ → ℝ) : Prop where
  seq_mem : ∀ n, MemLp (f n) 2 μ
  lim_mem : MemLp g 2 μ
  tendsto : Tendsto (fun n => ∫ z, (f n z-g z)^2 ∂μ) atTop (𝓝 0)

theorem SquareLimit.of_lp {μ : Measure ℂ} {f : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hf : ∀ n, MemLp (f n) 2 μ) (hg : MemLp g 2 μ)
    (ht : Tendsto (fun n => (hf n).toLp (f n)) atTop (𝓝 (hg.toLp g))) : SquareLimit μ f g := by
  refine ⟨hf,hg,?_⟩
  have hh := (ht.dist (tendsto_const_nhds (x := hg.toLp g))).pow 2
  simpa only [dist_self,zero_pow (by decide : (2:ℕ)≠0),toLp2_dist_sq] using hh

theorem SquareLimit.add {μ : Measure ℂ} {f g : ℕ → ℂ → ℝ} {F G : ℂ → ℝ}
    (hf : SquareLimit μ f F) (hg : SquareLimit μ g G) :
    SquareLimit μ (fun n z => f n z+g n z) (fun z => F z+G z) := by
  refine SquareLimit.of_lp (fun n => (hf.seq_mem n).add (hg.seq_mem n)) (hf.lim_mem.add hg.lim_mem) ?_
  exact (lp_two_tendsto hf.seq_mem hf.lim_mem hf.tendsto).add
    (lp_two_tendsto hg.seq_mem hg.lim_mem hg.tendsto)

theorem SquareLimit.sub_const {μ : Measure ℂ} [IsFiniteMeasure μ] {f : ℕ → ℂ → ℝ} {F : ℂ → ℝ}
    (hf : SquareLimit μ f F) (m : ℝ) : SquareLimit μ (fun n z => f n z-m) (fun z => F z-m) := by
  refine SquareLimit.of_lp (fun n => (hf.seq_mem n).sub (memLp_const m)) (hf.lim_mem.sub (memLp_const m)) ?_
  exact (lp_two_tendsto hf.seq_mem hf.lim_mem hf.tendsto).sub_const ((memLp_const (μ := μ) (p := 2) m).toLp _)

theorem SquareLimit.bdd_mul {μ : Measure ℂ} {f : ℕ → ℂ → ℝ} {F k : ℂ → ℝ}
    (hf : SquareLimit μ f F) (hm : AEStronglyMeasurable k μ) {C : ℝ} (hb : ∀ᵐ z ∂μ, |k z| ≤ C) :
    SquareLimit μ (fun n z => k z*f n z) (fun z => k z*F z) := by
  have hK := memLp_top_of_bound hm C hb
  refine ⟨fun n => hK.fun_mul (hf.seq_mem n),hK.fun_mul hf.lim_mem,?_⟩
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _))
    (.of_forall fun n => ?_) (by simpa only [mul_zero] using hf.tendsto.const_mul (C^2))
  rw [← integral_const_mul]
  have hi : Integrable (fun z => (k z*f n z-k z*F z)^2) μ := ((hK.fun_mul (hf.seq_mem n)).sub (hK.fun_mul hf.lim_mem)).integrable_sq
  have hi' : Integrable (fun z => (f n z-F z)^2) μ := ((hf.seq_mem n).sub hf.lim_mem).integrable_sq
  apply integral_mono_ae hi (hi'.const_mul _)
  filter_upwards [hb] with z hz
  rw [← mul_sub,mul_pow,← sq_abs (k z)]
  exact mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hz)).mpr hz) (sq_nonneg _)

theorem SquareLimit.compact_mul {K : Set ℂ} (hK : IsCompact K) {f : ℕ → ℂ → ℝ} {F k : ℂ → ℝ}
    (hf : SquareLimit (volume.restrict K) f F) (hk : Continuous k) :
    SquareLimit (volume.restrict K) (fun n z => k z*f n z) (fun z => k z*F z) := by
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn hk.continuousOn
  apply hf.bdd_mul hk.aestronglyMeasurable (C := C)
  filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz using hC z hz

theorem mollifier_SquareLimit {w : ℂ → ℝ} (hw : ∀ K : Set ℂ, IsCompact K → MemLp w 2 (volume.restrict K))
    {K : Set ℂ} (hK : IsCompact K) : SquareLimit (volume.restrict K) (smoothed w) w :=
  ⟨fun n => compact_memLp_of_continuous (smoothed_smooth (locallyIntegrable_of_compact_memLp hw) n).continuous hK,
    hw _ hK,mollifier_local_square hw hK⟩

theorem diff_components (A : ℂ →L[ℝ] ℝ) (z : ℂ) :
    A z = z.re*A 1+z.im*A Complex.I := by
  have hh : z.re • (1:ℂ)+ z.im • Complex.I = z := by simp [Complex.real_smul]
  calc
    _ = A (z.re • 1 + z.im • Complex.I) := congrArg _ hh.symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

/-- Test div(c∇w)=0 by η²(w−m) using local L² approximations, and pass each
of the value and gradient terms under the test integrals. -/
theorem conductive_cutoff_identity {w : ℂ → ℝ} {D : ℂ → ℂ} {c : ℂ → ℝ}
    (hw : WeakSpatialGradient w D) (hc : ConductiveGradient c D)
    (hcm : Measurable c) {C : ℝ} (hC : ∀ z, |c z| ≤ C)
    {η : ℂ → ℝ} (hη : IsTestOn univ η) (m : ℝ) :
    ∫ z in tsupport η, c z * (D z).re *
        (η z^2*(D z).re + 2*η z*spatialD 1 η z*(w z-m)) +
      c z * (D z).im * (η z^2*(D z).im + 2*η z*spatialD Complex.I η z*(w z-m)) = 0 := by
  let K := tsupport η
  let μ := (volume : Measure ℂ).restrict K
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hη.2.1.isCompact.measure_lt_top.ne
  let f := smoothed w
  have hW (K : Set ℂ) (hK : IsCompact K) : MemLp w 2 (volume.restrict K) := (hw.1 K hK).1
  have hD (A : ℂ →L[ℝ] ℝ) (K : Set ℂ) (hK : IsCompact K) : MemLp (fun z => A (D z)) 2 (volume.restrict K) :=
    (hw.1 K hK).2.continuousLinearMap_comp A
  have hs (n) : ContDiff ℝ ∞ (f n) := smoothed_smooth (locallyIntegrable_of_compact_memLp hW) n
  let F (e : ℂ) (n : ℕ) (z : ℂ) :=
    η z^2*spatialD e (f n) z + 2*η z*spatialD e η z*(f n z-m)
  let G (e : ℂ) (A : ℂ →L[ℝ] ℝ) (z : ℂ) :=
    η z^2*A (D z) + 2*η z*spatialD e η z*(w z-m)
  have hc' : MemLp c ⊤ μ := memLp_top_of_bound hcm.aestronglyMeasurable C (.of_forall hC)
  have hA (A : ℂ →L[ℝ] ℝ) : MemLp (fun z => c z*A (D z)) 2 μ := hc'.fun_mul (hD A K hη.2.1)
  have hsq (e : ℂ) (A : ℂ →L[ℝ] ℝ) (he : ∀ n, spatialD e (f n) = smoothed (fun z => A (D z)) n) :
      SquareLimit μ (F e) (G e A) := by
    have hu := (mollifier_SquareLimit hW hη.2.1).sub_const m
    have h₁ := (mollifier_SquareLimit (hD A) hη.2.1).compact_mul hη.2.1 (hη.1.continuous.pow 2)
    have h₂ := hu.compact_mul hη.2.1 (((continuous_const (y := (2:ℝ))).mul hη.1.continuous).mul (spatialD_test hη e).1.continuous)
    dsimp only [F,G]; simp_rw [he]
    exact h₁.add h₂
  have hx := hsq 1 Complex.reCLM (fun n => (hw.mollified_partials n).1)
  have hy := hsq Complex.I Complex.imCLM (fun n => (hw.mollified_partials n).2)
  have hlim (e : ℂ) (A : ℂ →L[ℝ] ℝ) (hh : SquareLimit μ (F e) (G e A)) :
      Tendsto (fun n => ∫ z, (c z*A (D z))*F e n z ∂μ) atTop (𝓝 (∫ z, (c z*A (D z))*G e A z ∂μ)) :=
    local_square_pair_tendsto (fun _ => hA A) hh.seq_mem (hA A) hh.lim_mem (by simp) hh.tendsto
  let φ (n : ℕ) (z : ℂ) := η z^2*(f n z-m)
  have htest (n) : IsTestOn univ (φ n) :=
    ⟨(hη.1.pow 2).mul ((hs n).sub contDiff_const),(hη.2.1.comp_left (g := fun x : ℝ => x^2) (by norm_num)).mul_right,subset_univ _⟩
  have hp (n) (z : ℂ) (e : ℂ) : spatialD e (φ n) z = F e n z := by
    have h := ((hη.1.differentiable (by simp) z).hasFDerivAt.pow 2).mul
      (((hs n).differentiable (by simp) z).hasFDerivAt.sub_const m)
    change fderiv ℝ (fun z => η z^2*(f n z-m)) z e = _
    rw [show (fun z => η z^2*(f n z-m)) = ((fun z => η z^2)*(fun z => f n z-m)) from rfl,h.fderiv]
    simp [F,spatialD]
    ring
  have hsupp (n) : tsupport (φ n) ⊆ K := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    exact hz (by simp [φ,image_eq_zero_of_notMem_tsupport hn])
  have he (n) : (∫ z, (c z*Complex.reCLM (D z))*F 1 n z ∂μ) +
      (∫ z, (c z*Complex.imCLM (D z))*F Complex.I n z ∂μ) = 0 := by
    have h := hc _ (htest n)
    have eq (z : ℂ) : c z*fderiv ℝ (φ n) z (D z) = (c z*(D z).re)*F 1 n z + (c z*(D z).im)*F Complex.I n z := by
      rw [diff_components]
      change c z*((D z).re*spatialD 1 (φ n) z+(D z).im*spatialD Complex.I (φ n) z) = _
      rw [hp,hp]; ring
    have H : (∫ z in K, c z*fderiv ℝ (φ n) z (D z)) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by
        rw [fderiv_of_notMem_tsupport ℝ (fun hh => hz (hsupp n hh)),zero_apply,mul_zero]),h]
    simp_rw [eq] at H
    rw [← integral_add (((hA Complex.reCLM).fun_mul (hx.seq_mem n) : MemLp _ 1 μ).integrable (by norm_num))
      (((hA Complex.imCLM).fun_mul (hy.seq_mem n) : MemLp _ 1 μ).integrable (by norm_num))]
    exact H
  have ht := (hlim _ _ hx).add (hlim _ _ hy)
  have hzero := tendsto_nhds_unique ht (tendsto_const_nhds (x := (0:ℝ)) |>.congr (fun n => (he n).symm))
  change (∫ z, (c z*Complex.reCLM (D z))*G 1 Complex.reCLM z +
    (c z*Complex.imCLM (D z))*G Complex.I Complex.imCLM z ∂μ) = 0
  rw [integral_add (((hA Complex.reCLM).fun_mul hx.lim_mem : MemLp _ 1 μ).integrable (by norm_num))
      (((hA Complex.imCLM).fun_mul hy.lim_mem : MemLp _ 1 μ).integrable (by norm_num))]
  exact hzero

end Muskat.Two
