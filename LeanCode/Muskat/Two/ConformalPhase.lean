module

public import Muskat.Two.Conjugate

@[expose] public section

/-! Complex analyticity in constant-conductivity phases from weak conjugacy. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace Muskat.Two

theorem mollifierRadius_tendsto : Tendsto (fun n => (smoothingBump n).rOut) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

theorem smoothed_joint {f : ℂ → ℝ} (hf : Continuous f) (z : ℂ) :
    Tendsto (fun p : ℕ × ℂ => smoothed f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (f z)) := by
  apply ContDiffBump.convolution_tendsto_right (μ := volume) (φ := fun p : ℕ × ℂ => smoothingBump p.1)
    (g := fun _ => f) (k := Prod.snd) (mollifierRadius_tendsto.comp tendsto_fst) (.of_forall fun _ => hf.aestronglyMeasurable)
  · exact (hf.tendsto z).comp tendsto_snd
  · exact tendsto_snd

/-- On any open set of constant positive conductivity k, a continuous weak
conjugate pair gives the holomorphic function u+i v/k. Mollification recovers
the classical Cauchy-Riemann equations strictly inside the phase. -/
theorem analytic_constant_phase {u v : ℂ → ℝ} {D : ℂ → ℂ} {m : ℂ → ℝ}
    (hu : Continuous u) (hv : Continuous v) (hw : WeakSpatialGradient u D)
    (hc : WeakSpatialGradient v (conjugateGradient m D)) {U : Set ℂ} (hU : IsOpen U)
    {k : ℝ} (hk : k ≠ 0) (hm : ∀ z ∈ U,m z=k) :
    AnalyticOnNhd ℂ (fun z => (⟨u z,v z/k⟩ : ℂ)) U := by
  let F (z : ℂ) : ℂ := ⟨u z,v z/k⟩
  let f (n : ℕ) (z : ℂ) : ℂ := ⟨smoothed u n z,smoothed v n z/k⟩
  have cc : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk (hv.div_const k))
  have hl : TendstoLocallyUniformly f F atTop := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro z
    have hh : Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)) :=
      Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
        ((smoothed_joint hu z).prodMk_nhds ((smoothed_joint hv z).div_const k))
    exact (((cc.tendsto z).comp tendsto_snd).prodMk_nhds hh).mono_right (nhds_le_uniformity _)
  apply DifferentiableOn.analyticOnNhd _ hU
  intro z hz
  obtain ⟨r,hr,hB⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hz)
  let V := ball z (r/2)
  have hopen : IsOpen V := isOpen_ball
  have hmem : z ∈ V := mem_ball_self (half_pos hr)
  suffices hh : DifferentiableOn ℂ F V from (hh _ hmem).differentiableAt (hopen.mem_nhds hmem) |>.differentiableWithinAt
  apply (hl.tendstoLocallyUniformlyOn (s := V)).differentiableOn _ hopen
  filter_upwards [mollifierRadius_tendsto.eventually_lt_const (half_pos hr)] with n hn
  intro x hx
  let κ := (smoothingBump n).normed volume
  have hφ (y : ℂ) (hy : κ y ≠ 0) : x-y ∈ U := by
    have hh : y ∈ Function.support ((smoothingBump n).normed volume) := hy
    rw [(smoothingBump n).support_normed_eq] at hh
    apply hB
    rw [mem_ball_iff_norm]
    have h := norm_sub_le (x-z) y
    rw [show x-z-y = x-y-z by abel] at h
    linarith [mem_ball_iff_norm.mp hx,mem_ball_zero_iff.mp hh]
  have hmap (y : ℂ) (hy : κ y ≠ 0) :
      (conjugateGradient m D (x-y)).re = -k*(D (x-y)).im ∧
        (conjugateGradient m D (x-y)).im = k*(D (x-y)).re := by
    simp [conjugateGradient,hm _ (hφ y hy),Complex.real_smul,Complex.mul_re,Complex.mul_im]
  have h₁ : smoothed (fun z => (conjugateGradient m D z).re) n x = -k*smoothed (fun z => (D z).im) n x := by
    rw [smoothed,smoothed,← integral_const_mul]
    congr 1; funext y
    change κ y*(conjugateGradient m D (x-y)).re = -k*(κ y*(D (x-y)).im)
    by_cases h : κ y = 0
    · simp [h]
    · rw [(hmap y h).1]; ring
  have h₂ : smoothed (fun z => (conjugateGradient m D z).im) n x = k*smoothed (fun z => (D z).re) n x := by
    rw [smoothed,smoothed,← integral_const_mul]
    congr 1; funext y
    change κ y*(conjugateGradient m D (x-y)).im = k*(κ y*(D (x-y)).re)
    by_cases h : κ y = 0
    · simp [h]
    · rw [(hmap y h).2]; ring
  have hd₁ := congrFun (hc.mollified_partials n).1 x
  have hd₂ := congrFun (hc.mollified_partials n).2 x
  rw [h₁,← (hw.mollified_partials n).2] at hd₁
  rw [h₂,← (hw.mollified_partials n).1] at hd₂
  have hu' := ((smoothed_smooth (hu.locallyIntegrable (μ := volume)) n).differentiable (by simp) x).hasFDerivAt
  have hv' := ((smoothed_smooth (hv.locallyIntegrable (μ := volume)) n).differentiable (by simp) x).hasFDerivAt
  let L := (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ)
  have he : HasFDerivAt (f n) (L.comp ((fderiv ℝ (smoothed u n) x).prod (k⁻¹ • fderiv ℝ (smoothed v n) x))) x := by
    have HH := L.hasFDerivAt.comp x (hu'.prodMk (hv'.const_smul k⁻¹))
    convert! HH using 1
    funext y; apply Complex.ext <;> simp [f,L,Complex.equivRealProdCLM_symm_apply,div_eq_mul_inv,mul_comm]
    exact Or.inl (by field_simp [hk])
  apply (he.complexOfReal_hasFDerivAt ?_).differentiableAt.differentiableWithinAt
  change (⟨spatialD Complex.I (smoothed u n) x,k⁻¹*spatialD Complex.I (smoothed v n) x⟩ : ℂ) =
    Complex.I*(⟨spatialD 1 (smoothed u n) x,k⁻¹*spatialD 1 (smoothed v n) x⟩ : ℂ)
  rw [hd₁,hd₂]
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,hk]

end Muskat.Two
