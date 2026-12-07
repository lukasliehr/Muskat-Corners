module

public import Muskat.Two.HydraulicEstimates

@[expose] public section

/-! Compactness at varying times and identification of the hydraulic limit
by whole-plane transmission uniqueness. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem eq_of_ae_gradient {u v : ℂ → ℝ} {D E : ℂ → ℂ} (cu : Continuous u) (cv : Continuous v)
    (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v E) (he : D =ᵐ[volume] E)
    (h0 : u 0 = v 0) : u = v := by
  let G := D-E
  let w := u-v
  have hw : WeakSpatialGradient w G := hu.sub hv
  have hz : ∀ᵐ z : ℂ, G z = 0 := he.mono fun z hh => sub_eq_zero.mpr hh
  have hc : ConductiveGradient (fun _ => 1) G := by
    intro φ _
    apply integral_eq_zero_of_ae
    filter_upwards [hz] with z h
    simp only [h,map_zero,mul_zero,Pi.zero_apply]
  have hE (R) : diskEnergy G 0 R = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_of_ae (s := closedBall 0 R) hz] with z h
    simp only [energyDensity_norm,h,norm_zero,Pi.zero_apply,zero_pow (by decide : (2:ℕ)≠0)]
  obtain ⟨B,_,hB⟩ := normalized_value_bound (l := 1) (M := 1) (by norm_num) (by norm_num)
  funext z
  have hh := hB (cu.sub cv) (show w 0 = 0 from sub_eq_zero.mpr h0) hw hc measurable_const
    (fun _ => ⟨le_rfl, le_rfl⟩) (‖z‖+1) (by positivity) z (mem_closedBall_zero_iff.mpr (by linarith))
  rw [hE,Real.sqrt_zero,mul_zero] at hh
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)

theorem ae_viscosity_tendsto {I : Set ℝ} (S : TwoFluid I) {t : I} {tn : ℕ → I} (ht : Tendsto tn atTop (𝓝 t)) :
    ∀ᵐ z : ℂ, Tendsto (fun n => viscosityAt S (tn n) z) atTop (𝓝 (viscosityAt S t z)) := by
  apply ae_phaseValue_tendsto (S.lipschitz.choose_spec t t.property).continuous
  intro x
  exact ((continuousHeight S).tendsto (t,x)).comp (ht.prodMk_nhds tendsto_const_nhds)

/-- Subsequences at converging times in a fixed bounded dissipation class
recover the actual stream and pressure at the limiting time. The same
weighted disk bound survives with its original constant. -/
theorem hydraulic_subsequence {I : Set ℝ} (S : TwoFluid I) {a P : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    (hP : 0 ≤ P) {t : I} {tn : ℕ → I} (ht : Tendsto tn atTop (𝓝 t))
    (H : ∀ n, HydraulicState S (tn n)) (T : HydraulicState S t)
    (hle : ∀ n, DissipationBound S a P (tn n)) (htle : ∃ Q ≥ 0, DissipationBound S a Q t) :
    DissipationBound S a P t ∧ ∃ s : ℕ → ℕ, StrictMono s ∧
      TendstoLocallyUniformly (fun n => (H (s n)).stream) T.stream atTop ∧
      TendstoLocallyUniformly (fun n => (H (s n)).conjugate) T.conjugate atTop := by
  let l := min S.μLower S.μUpper
  let M := max S.μLower S.μUpper
  let b := hydraulicSlope S
  let F := horizontalField b
  let D (n : ℕ) := hydraulicGradient S (tn n)
  let c (n : ℕ) := viscosityAt S (tn n)
  let m := viscosityAt S t
  have hl : 0 < l := lt_min S.viscosities.1 S.viscosities.2
  have hM : 0 < M := S.viscosities.1.trans_le (le_max_left ..)
  have he (n z) : l ≤ c n z ∧ c n z ≤ M := phase_range _ _ _ _
  have hem (z) : l ≤ m z ∧ m z ≤ M := phase_range _ _ _ _
  have ch (n) : Measurable (c n) := viscosityAt_measurable S (tn n).property
  have cm : Measurable m := viscosityAt_measurable S t.property
  have bound := hydraulic_locally_bounded S tn H hle
  have hlim := ae_viscosity_tendsto S ht
  obtain ⟨s,w,q,G,hs,cw,cq,hw,hq,hweak,hG,hqG,hC⟩ := conjugate_compactness hl hM
    (fun n => (H n).stream_cont) (fun n => (H n).conjugate_cont) (fun n => (H n).stream_gradient)
    (fun n => (H n).conjugate_gradient) (fun n => (H n).stream_equation) (fun n => (H n).conjugate_equation)
    ch cm he hlim bound
  have hD (n K) (hK : IsCompact K) : MemLp (D (s n)) 2 (volume.restrict K) := ((H (s n)).stream_gradient.1 _ hK).2
  have hF (K) (hK : IsCompact K) : MemLp F 2 (volume.restrict K) := horizontalField_memLp b hK
  have hD' (n K) (hK : IsCompact K) : MemLp (D (s n)-F) 2 (volume.restrict K) := (hD n K hK).sub (hF K hK)
  have hw' := hweak.sub_fixed hD hF
  have hB (K : Set ℂ) (hK : IsCompact K) : ∃ A : ℝ, ∀ n, (∫ z in K, ‖(D (s n)-F) z‖^2) ≤ A := by
    obtain ⟨R₀,hR₀,hR⟩ := hK.isBounded.exists_pos_norm_lt
    let R := R₀+1
    have hr : 1 ≤ R := by dsimp only [R]; linarith
    have hk : K ⊆ closedBall (0:ℂ) R := fun z hz => mem_closedBall_zero_iff.mpr (by dsimp only [R]; linarith [hR z hz])
    refine ⟨(P/l)*R^(2*a),?_⟩
    intro n
    apply le_trans _ (diskEnergy_physical (tn (s n)).property (H (s n)) (hle (s n)) hr)
    simp only [diskEnergy,energyDensity_norm]
    exact setIntegral_mono_set ((hD' n _ (isCompact_closedBall (0:ℂ) R)).integrable_norm_pow (p := 2) (by norm_num))
      (.of_forall fun z => sq_nonneg _) (.of_forall hk)
  have hweight (R) (hR : 1 ≤ R) : weightedEnergy m (G-F) 0 R ≤ P*R^(2*a) :=
    hw'.weightedEnergy_le (fun n => ch (s n)) cm (fun n z => ⟨hl.le.trans (he _ _).1,(he _ _).2⟩)
      (fun z => hl.le.trans (hem z).1) (hlim.mono fun _ hx => hx.comp hs.tendsto_atTop) hD' hB 0 R (fun n => by
        simpa only [D,F,b,c,Function.comp_apply,weightedEnergy_physical] using hle (s n) R hR)
  have hg (R) (hR : 1 ≤ R) : diskEnergy (G-F) 0 R ≤ (P/l)*R^(2*a) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl,mul_comm]
    exact (weightedEnergy_lower cm hl hem (hw' _ (isCompact_closedBall ..)).1).trans (hweight R hR)
  obtain ⟨Q,hQ,hT⟩ := htle
  obtain ⟨B,hbound⟩ := S.bounded
  have unique := scalar_unique_affine (S.lipschitz.choose_spec t t.property).continuous (hbound t t.property)
    S.viscosities.1 S.viscosities.2 cw T.stream_cont hG T.stream_gradient hC T.stream_equation hF
    ha ha' (div_nonneg hP hl.le) (div_nonneg hQ hl.le) hg (fun R hR => diskEnergy_physical t.property T hT hR)
  have htime : DissipationBound S a P t := by
    intro R hR
    rw [← weightedEnergy_physical]
    apply le_trans (le_of_eq ?_) (hweight R hR)
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := closedBall 0 R) unique.2] with z hz
    change m z * ‖hydraulicGradient S t z-F z‖^2 = m z * ‖G z-F z‖^2
    rw [hz]
  have h0w : w 0 = 0 := by
    apply tendsto_nhds_unique ((hw.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ 0))
    simpa only [Function.comp_apply,HydraulicState.stream_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have h0q : q 0 = 0 := by
    apply tendsto_nhds_unique ((hq.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ 0))
    simpa only [Function.comp_apply,HydraulicState.conjugate_zero] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have ew : w = T.stream := funext fun z => sub_eq_zero.mp (by simpa only [h0w,T.stream_zero,sub_zero] using unique.1 z)
  have eqc : q = T.conjugate := eq_of_ae_gradient cq T.conjugate_cont hqG T.conjugate_gradient
    (unique.2.mono fun z hz => congrArg (fun d => m z • (Complex.I*d)) hz) (h0q.trans T.conjugate_zero.symm)
  exact ⟨htime,s,hs,ew ▸ hw,eqc ▸ hq⟩

end Muskat.Two
