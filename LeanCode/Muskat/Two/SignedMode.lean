module

public import Muskat.Two.ModeSelection

@[expose] public section

/-! Continuity and unit-disk normalization fix the magnitude and sign of a pure cone limit. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology

namespace Muskat.Two

theorem fixed_sign_near_zero {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ≠ 0) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < σ*f r := by
  obtain ⟨R,hR,HR⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hn
  let σ : ℝ := if f R < 0 then -1 else 1
  have hσ : σ ≠ 0 := by dsimp [σ]; split_ifs <;> norm_num
  have hbig : 0 < σ*f R := by
    rcases (HR (show R ∈ Ioc 0 R from ⟨hR,le_rfl⟩)).lt_or_gt with h|h
    · simp [σ,h]
    · simp [σ,h,h.not_gt]
  refine ⟨σ,hσ,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  by_contra! h
  obtain ⟨u,hu,he⟩ := intermediate_value_Icc hr.2 ((continuous_const.mul hc).continuousOn :
    ContinuousOn (fun x => σ*f x) (Icc r R)) (show (0:ℝ) ∈ Icc (σ*f r) (σ*f R) from ⟨h,hbig.le⟩)
  exact (mul_ne_zero hσ (HR ⟨hr.1.trans_le hu.1,hu.2⟩)) he

/-- A single nonvanishing evaluation prevents a change of sign. Compactness
upgrades the resulting unique normalized limit to convergence at every scale. -/
theorem signed_limit_of_pure {Φ U : ℂ → ℂ} {c v : ℂ}
    (hΦ : Continuous Φ) (hU : Continuous U) (hv : (U v).re ≠ 0)
    (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r) (pure : PureCornerLimits Φ c U) :
    ∃ γ : ℝ, γ ≠ 0 ∧ TendstoLocallyUniformly (normalizedCornerMap Φ c) (fun z => γ • U z) (𝓝[>] 0) := by
  let F := normalizedCornerMap Φ c
  let M := coordinateAmplitude Φ c
  let f (r : ℝ) := (Φ (zoom c r v)-Φ c).re
  have hfc : Continuous f := by unfold f zoom; fun_prop
  have he (r : ℝ) : (F r v).re = (M r)⁻¹*f r := by
    dsimp only [F,normalizedCornerMap,M,f]; rw [Complex.smul_re,smul_eq_mul]
  have hlim {r : ℕ → ℝ} {γ : ℝ} (H : TendstoLocallyUniformly (fun n => F (r n)) (fun z => γ • U z) atTop) :
      Tendsto (fun n => (F (r n) v).re) atTop (𝓝 (γ*(U v).re)) := by
    have H' := H.tendsto_comp (((continuous_const (y := γ)).smul hU).continuousAt (x := v)) (tendsto_const_nhds (x := v))
    simpa only [Complex.smul_re,smul_eq_mul,Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp H'
  have hn : ∀ᶠ r : ℝ in 𝓝[>] 0, f r ≠ 0 := by
    by_contra! hn
    obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently
      (hn.and_eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)))
    obtain ⟨j,hj,γ,hγ,HC⟩ := pure r (fun n => (hr' n).2) hr
    have H := hlim HC
    have Hz (n) : (F (r (j n)) v).re = 0 := by rw [he,(hr' (j n)).1,mul_zero]
    simp_rw [Hz] at H
    exact (mul_ne_zero hγ hv) (tendsto_nhds_unique H tendsto_const_nhds)
  obtain ⟨σ,hσ,hsg⟩ := fixed_sign_near_zero hfc hn
  have hsg' : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < σ*(F r v).re := by
    filter_upwards [hsg,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hh hr
    rw [he,mul_left_comm]; exact mul_pos (inv_pos.mpr (hM r hr)) hh
  let B := coordinateAmplitude U 0 1
  have normSign {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0)) {γ : ℝ} (hγ : γ ≠ 0)
      (H : TendstoLocallyUniformly (fun n => F (r n)) (fun z => γ • U z) atTop) :
      |γ| *B = 1 ∧ 0 < σ*(γ*(U v).re) := by
    have hc : Continuous (fun z => γ • U z) := (continuous_const (y := γ)).smul hU
    have H' := coordinateAmplitude_tendsto (fun n => normalizedCornerMap_continuous hΦ c (r n)) hc H 0 1
    have ha (n : ℕ) : coordinateAmplitude (F (r n)) 0 1 = 1 := by
      change coordinateAmplitude (normalizedCornerMap Φ c (r n)) 0 1 = 1
      rw [normalizedCornerMap_amplitude hΦ c (hr n) zero_le_one,mul_one,div_self (hM _ (hr n)).ne']
    change Tendsto (fun n => coordinateAmplitude (F (r n)) 0 1) atTop _ at H'
    simp_rw [ha] at H'
    rw [coordinateAmplitude_smul hU] at H'
    refine ⟨tendsto_nhds_unique H' tendsto_const_nhds,?_⟩
    have hevent := ht.eventually hsg'
    have hnon := ge_of_tendsto ((hlim H).const_mul σ) (hevent.mono (fun _ a => a.le))
    exact lt_of_le_of_ne hnon (mul_ne_zero hσ (mul_ne_zero hγ hv)).symm
  obtain ⟨d,hd,γ,hγ,HC⟩ := pure CornerModePair.dyadic CornerModePair.dyadic_pos CornerModePair.dyadic_zero
  have Hγ := normSign (fun n => CornerModePair.dyadic_pos (d n)) (CornerModePair.dyadic_zero.comp hd.tendsto_atTop) hγ HC
  have hB : B ≠ 0 := by intro h; rw [h,mul_zero] at Hγ; exact zero_ne_one Hγ.1
  refine ⟨γ,hγ,tendstoLocallyUniformly_iff_forall_isCompact.mpr ?_⟩
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra hh
  have hfre : ∃ᶠ r in 𝓝[>] (0:ℝ), ¬∀ z ∈ K, dist (γ • U z) (F r z) < ε := not_eventually.mp hh
  obtain ⟨r,hr,hr'⟩ := exists_seq_forall_of_frequently (hfre.and_eventually (self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)))
  obtain ⟨j,hj,δ,hδ,HL⟩ := pure r (fun n => (hr' n).2) hr
  have Hδ := normSign (fun n => (hr' (j n)).2) (hr.comp hj.tendsto_atTop) hδ HL
  have habs : |δ| = |γ| := mul_right_cancel₀ hB (Hδ.1.trans Hγ.1.symm)
  have heq : δ = γ := by
    rcases abs_eq_abs.mp habs with h|h
    · exact h
    · exfalso; rw [h,neg_mul,mul_neg] at Hδ
      linarith [Hδ.2,Hγ.2]
  subst δ
  have He := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp HL K hK) ε hε
  obtain ⟨n,hn⟩ := He.exists
  exact (hr' (j n)).1 hn

end Muskat.Two
