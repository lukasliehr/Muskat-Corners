module

public import Muskat.Two.NormalizedCornerMap
public import Muskat.Two.SelectorProfile

@[expose] public section

/-! # Evaluating a signed homogeneous tangent on the actual right graph -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof Real
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Two

theorem scale_half_right : Tendsto (fun r : ℝ => r/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · have H : ContinuousAt (fun r : ℝ => r/2) 0 := by fun_prop
    simpa only [zero_div] using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr using (show 0<r/2 from half_pos (show 0<r from hr))

theorem selectedTraceProfile_of_mode {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper)
    (t : I) (x q k γ : ℝ) (U : ℂ → ℂ) (cU : Continuous U) (hk : k ∈ Ioo (0:ℝ) 2) (hk' : k ≠ 1)
    (hγ : γ ≠ 0) (hom : ∀ s : ℝ, 0 < s → ∀ z, U (s • z) = s^k • U z)
    (hU : (U (⟨1,q⟩:ℂ)).re ≠ 0)
    (hsec : Tendsto (fun r => (S.f t (x+r)-S.f t x)/r) (𝓝[>] 0) (𝓝 q))
    (hM : ∀ r > 0, 0 < cornerAmplitude S hμ t x r)
    (hlim : TendstoLocallyUniformly (normalizedCornerMap (hydraulicCoordinate S hμ t) (apex (S.f t) x))
      (fun z => γ • U z) (𝓝[>] 0)) : SelectedTraceProfile S hμ t x := by
  let c := apex (S.f t) x
  let Φ := hydraulicCoordinate S hμ t
  let N := normalizedCornerMap Φ c
  let M := coordinateAmplitude Φ c
  let w : ℂ := ⟨1,q⟩
  let A := γ*(U w).re
  let S₀ (z : ℂ) := γ • U z
  have cS : Continuous S₀ := continuous_const_smul γ |>.comp cU
  have H (z : ℂ) : Tendsto (fun r => N r z) (𝓝[>] 0) (𝓝 (S₀ z)) :=
    (tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (mem_univ z)
  have he (y : ℝ) (hy : 0<y) : (S₀ (y • w)).re = A*y^k := by
    change (γ • U (y • w)).re = γ*(U w).re*y^k
    rw [hom y hy]
    simp only [Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  have hA : A ≠ 0 := mul_ne_zero hγ hU
  have hbase : (S₀ w).re = A := by simp [S₀,A,Complex.real_smul,Complex.mul_re]
  refine ⟨hM,k,hk,hk',A,hA,?_,?_⟩
  · have h₁ := Complex.continuous_re.continuousAt.tendsto.comp (H ((1/2:ℝ) • w))
    have h₂ := Complex.continuous_re.continuousAt.tendsto.comp ((H w).comp scale_half_right)
    change Tendsto (fun r => (N r ((1/2:ℝ) • w)).re) _ (𝓝 ((S₀ ((1/2:ℝ) • w)).re)) at h₁
    change Tendsto (fun r => (N (r/2) w).re) _ (𝓝 ((S₀ w).re)) at h₂
    rw [he _ (by norm_num)] at h₁
    rw [hbase] at h₂
    have H' := h₁.div h₂ hA
    rw [mul_div_cancel_left₀ _ hA] at H'
    apply H'.congr'
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),h₂.eventually_ne hA] with r hr hne
    have hmid : 0 < r/2 := half_pos hr
    have ht : N r ((1/2:ℝ) • w) = (M (r/2)/M r) • N (r/2) w := by
      have hmr : M r ≠ 0 := (hM r hr).ne'
      have hmr' : M (r/2) ≠ 0 := (hM _ hmid).ne'
      change (M r)⁻¹ • (Φ (zoom c r ((1/2:ℝ) • w))-Φ c) =
        (M (r/2)/M r) • ((M (r/2))⁻¹ • (Φ (zoom c (r/2) w)-Φ c))
      rw [smul_smul,show M (r/2)/M r*(M (r/2))⁻¹ = (M r)⁻¹ by field_simp]
      rw [show zoom c r ((1/2:ℝ) • w) = zoom c (r/2) w by unfold zoom; rw [smul_smul]; ring_nf]
    change (N r ((1/2:ℝ) • w)).re/(N (r/2) w).re = M (r/2)/M r
    rw [ht]; simp [Complex.real_smul,Complex.mul_re,hne]
  · let J := Icc (1/2:ℝ) 3
    let Z (r y : ℝ) : ℂ := ⟨y,(S.f t (x+r*y)-S.f t x)/r⟩
    let P (y : ℝ) : ℂ := y • w
    have py (y : ℝ) : P y = (⟨y,q*y⟩ : ℂ) := by apply Complex.ext <;> simp [P,w,Complex.real_smul,mul_comm]
    have hg (y : ℝ) (hy : y ∈ J) : Tendsto (fun p : ℝ × ℝ => Z p.1 p.2)
        ((𝓝[>] 0) ×ˢ (𝓝[J] y)) (𝓝 (P y)) := by
      let l := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[J] y)
      have hr : Tendsto Prod.fst l (𝓝[>] (0:ℝ)) := tendsto_fst
      have hy' : Tendsto Prod.snd l (𝓝 y) := tendsto_snd.mono_right nhdsWithin_le_nhds
      have hxy : Tendsto (fun p : ℝ × ℝ => p.1*p.2) l (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
        · simpa only [zero_mul] using (hr.mono_right nhdsWithin_le_nhds).mul hy'
        · filter_upwards [hr self_mem_nhdsWithin,hy' (Ioi_mem_nhds (show 0<y by linarith [hy.1]))]
            with p h₁ h₂ using (show 0<p.1*p.2 from mul_pos (show 0<p.1 from h₁) (show 0<p.2 from h₂))
      have h := (hsec.comp hxy).mul hy'
      rw [py]
      apply Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp (hy'.prodMk_nhds ?_)
      apply h.congr'
      filter_upwards [hr self_mem_nhdsWithin,hy' (Ioi_mem_nhds (show 0<y by linarith [hy.1]))] with p hp hpy
      change (S.f t (x+p.1*p.2)-S.f t x)/(p.1*p.2)*p.2 = _
      field_simp [ne_of_gt (show 0<p.1 from hp),ne_of_gt (show 0<p.2 from hpy)]
    apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (isCompact_Icc (a := (1/2:ℝ)) (b := 3))).mp
    apply tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr
    intro y hy
    let l := (𝓝[>] (0:ℝ)) ×ˢ (𝓝[J] y)
    have zlim := hg y hy
    have hr : Tendsto Prod.fst l (𝓝[>] (0:ℝ)) := tendsto_fst
    have cont := cS.continuousAt.tendsto.comp zlim
    have close := (tendstoLocallyUniformly_iff_forall_tendsto.mp hlim (P y)).comp (hr.prodMk zlim)
    have HN : Tendsto (fun p : ℝ × ℝ => N p.1 (Z p.1 p.2)) l (𝓝 (S₀ (P y))) := cont.congr_uniformity close
    have HN' := Complex.continuous_re.continuousAt.tendsto.comp HN
    change Tendsto (fun p : ℝ × ℝ => (N p.1 (Z p.1 p.2)).re) l (𝓝 ((S₀ (P y)).re)) at HN'
    rw [show (S₀ (P y)).re=A*y^k from he y (by linarith [hy.1])] at HN'
    have hgraph : Tendsto (fun p : ℝ × ℝ => (auxiliaryTrace S hμ t (x+p.1*p.2)-auxiliaryTrace S hμ t x)/M p.1)
        l (𝓝 (A*y^k)) := by
      apply HN'.congr'
      filter_upwards [hr self_mem_nhdsWithin] with p hp
      have hh : zoom c p.1 (Z p.1 p.2) = apex (S.f t) (x+p.1*p.2) := by
        apply Complex.ext <;> simp [zoom,c,Z,apex,Complex.real_smul,Complex.mul_re,Complex.mul_im,ne_of_gt (show 0 < p.1 from hp)]
        <;> field_simp [ne_of_gt (show 0 < p.1 from hp)] <;> ring
      rw [auxiliaryTrace_at S hμ t.2,auxiliaryTrace_at S hμ t.2]
      change ((M p.1)⁻¹ • (Φ (zoom c p.1 (Z p.1 p.2))-Φ c)).re = _
      rw [hh,Complex.smul_re,smul_eq_mul,Complex.sub_re,div_eq_inv_mul]
      rfl
    have cy : ContinuousAt (fun y : ℝ => A*y^k) y := continuousAt_const.mul
      (Real.continuousAt_rpow_const _ _ (Or.inl (ne_of_gt (by linarith [hy.1] : 0 < y))))
    exact ((cy.tendsto.comp (tendsto_snd.mono_right nhdsWithin_le_nhds)).prodMk_nhds hgraph).mono_right (nhds_le_uniformity _)

end Muskat.Two
