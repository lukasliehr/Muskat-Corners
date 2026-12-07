module

public import Muskat.Two.AsymptoticCoordinate

@[expose] public section

/-! Properness and nonconstancy in each open phase of the hydraulic
coordinate. Both follow from the common flat tangent at infinity. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem HydraulicState.point_continuous {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (H : HydraulicState S t) : Continuous H.point :=
  Complex.equivRealProdCLM.symm.continuous.comp (H.stream_cont.prodMk H.conjugate_cont)

theorem flatCoordinate_eq_zero {b l h : ℝ} (hb : b ≠ 0) (hl : 0 < l) (hh : 0 < h) {z : ℂ} :
    flatCoordinate b l h z = 0 ↔ z = 0 := by
  constructor
  · intro hn
    have hc : flatConductivity l h z ≠ 0 := by unfold flatConductivity; split <;> first | exact hl.ne' | exact hh.ne'
    apply Complex.ext
    · exact (mul_eq_zero.mp (congrArg Complex.re hn)).resolve_left hb
    · exact (mul_eq_zero.mp (congrArg Complex.im hn)).resolve_left (mul_ne_zero hb hc)
  · rintro rfl; apply Complex.ext <;> simp [flatCoordinate]

theorem flatCoordinate_sphere_lower {b l h : ℝ} (hb : b ≠ 0) (hl : 0 < l) (hh : 0 < h) :
    ∃ c > 0, ∀ z ∈ sphere (0:ℂ) 1, c ≤ ‖flatCoordinate b l h z‖ := by
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMinOn
    (show (sphere (0:ℂ) 1).Nonempty from ⟨1,by simp⟩) (continuous_flatCoordinate b l h).norm.continuousOn
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  exact ⟨_,norm_pos_iff.mpr (mt (flatCoordinate_eq_zero hb hl hh).mp hn), fun z hz => hmin hz⟩

theorem hydraulic_linear_lower {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I} (H : HydraulicState S t) :
    ∃ c > 0, ∃ R > 0, ∀ z : ℂ, R ≤ ‖z‖ → c*‖z‖ ≤ ‖H.point z‖ := by
  let f := flatCoordinate (hydraulicSlope S) S.μLower S.μUpper
  let K := sphere (0:ℂ) 1
  obtain ⟨c,hc,hB⟩ := flatCoordinate_sphere_lower (hydraulicSlope_ne_zero S hμ) S.viscosities.1 S.viscosities.2
  obtain ⟨R,hR⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp (asymptoticCoordinate H) K (isCompact_sphere ..)) (c/2) (half_pos hc))
  refine ⟨c/2,half_pos hc,max R 1,zero_lt_one.trans_le (le_max_right ..),?_⟩
  intro z hz
  let r := ‖z‖
  have hp : 0 < r := zero_lt_one.trans_le ((le_max_right ..).trans hz)
  let y := r⁻¹ • z
  have hy : y ∈ K := by
    change dist y 0 = 1
    rw [dist_zero_right]; dsimp only [y]; rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_cancel₀ hp.ne']
  have h₁ := hB y hy
  have h₂ := hR r ((le_max_left ..).trans hz) y hy
  have hzo : zoom 0 r y = z := by simp [zoom,y,hp.ne']
  change dist (f y) (dilatedCoordinate H.point r y) < c/2 at h₂
  change c ≤ ‖f y‖ at h₁
  have hh := norm_le_norm_add_const_of_dist_le h₂.le
  rw [dilatedCoordinate,hzo,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,inv_mul_eq_div] at hh
  have hn : c/2 ≤ ‖H.point z‖/r := by linarith
  exact (le_div_iff₀ hp).mp hn

theorem hydraulicProper {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I} (H : HydraulicState S t) :
    IsProperMap H.point := by
  obtain ⟨c,hc,R,_,h⟩ := hydraulic_linear_lower hμ H
  apply isProperMap_iff_tendsto_cocompact.mpr ⟨H.point_continuous,?_⟩
  rw [← Metric.cobounded_eq_cocompact,← tendsto_norm_atTop_iff_cobounded]
  have hN := tendsto_norm_cobounded_atTop (E := ℂ)
  apply tendsto_atTop_mono' _ ((hN.eventually_ge_atTop R).mono fun z hz => h z hz)
  exact hN.const_mul_atTop hc

def openPhase (g : ℝ → ℝ) (upper : Bool) : Set ℂ := if upper then {z | g z.re < z.im} else below g

theorem isOpen_phase {g : ℝ → ℝ} (hg : Continuous g) (upper : Bool) : IsOpen (openPhase g upper) := by
  cases upper
  · exact isOpen_below hg
  · exact isOpen_lt (hg.comp Complex.continuous_re) Complex.continuous_im

def straighten (g : ℝ → ℝ) (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun z := ⟨z.re,z.im-g z.re⟩
  invFun z := ⟨z.re,z.im+g z.re⟩
  left_inv _ := Complex.ext rfl (sub_add_cancel ..)
  right_inv _ := Complex.ext rfl (add_sub_cancel_right ..)
  continuous_toFun := Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk (Complex.continuous_im.sub (hg.comp Complex.continuous_re)))
  continuous_invFun := Complex.equivRealProdCLM.symm.continuous.comp (Complex.continuous_re.prodMk (Complex.continuous_im.add (hg.comp Complex.continuous_re)))

theorem isConnected_phase {g : ℝ → ℝ} (hg : Continuous g) (upper : Bool) : IsConnected (openPhase g upper) := by
  let e := straighten g hg
  cases upper
  · have hset : openPhase g false = e ⁻¹' (Complex.im ⁻¹' Iio (0:ℝ)) := Set.ext fun z => by
      change z.im < g z.re ↔ z.im-g z.re < 0; exact sub_neg.symm
    rw [hset,e.isConnected_preimage]
    exact ((convex_Iio (𝕜 := ℝ) (0:ℝ)).linear_preimage Complex.imLm).isConnected ⟨-Complex.I,by simp⟩
  · have hset : openPhase g true = e ⁻¹' (Complex.im ⁻¹' Ioi (0:ℝ)) := Set.ext fun z => by
      change g z.re < z.im ↔ 0 < z.im-g z.re; exact sub_pos.symm
    rw [hset,e.isConnected_preimage]
    exact ((convex_Ioi (𝕜 := ℝ) (0:ℝ)).linear_preimage Complex.imLm).isConnected ⟨Complex.I,by simp⟩

theorem hydraulic_phase_nonconstant {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I}
    (H : HydraulicState S t) (upper : Bool) (a : ℝ) :
    ¬ EqOn H.stream (fun _ => a) (openPhase (S.f t) upper) := by
  intro h
  let z : ℂ := ⟨1,if upper then 1 else -1⟩
  obtain ⟨B,hB⟩ := S.bounded
  have hmem : ∀ᶠ r : ℝ in atTop, zoom 0 r z ∈ openPhase (S.f t) upper := by
    filter_upwards [eventually_gt_atTop B] with r hr
    have hb := abs_le.mp (hB t t.property r)
    cases upper <;> simp [openPhase,below,zoom,z,Complex.real_smul,Complex.mul_re,Complex.mul_im] <;> linarith
  have Hlim := ((asymptoticCoordinate H).tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have hc : Tendsto (fun r : ℝ => (dilatedCoordinate H.point r z).re) atTop (𝓝 (hydraulicSlope S)) := by
    have H := (Complex.continuous_re.tendsto _).comp Hlim
    change Tendsto (fun r : ℝ => (dilatedCoordinate _ r z).re) atTop (𝓝 (hydraulicSlope S*1)) at H
    simpa only [mul_one] using H
  have hzero : Tendsto (fun r : ℝ => (dilatedCoordinate H.point r z).re) atTop (𝓝 0) := by
    apply (show Tendsto (fun r : ℝ => a/r) atTop (𝓝 0) from tendsto_const_nhds.div_atTop tendsto_id).congr'
    filter_upwards [hmem] with r hr
    simp only [dilatedCoordinate,Complex.smul_re,smul_eq_mul,HydraulicState.point,inv_mul_eq_div,h hr]
  exact hydraulicSlope_ne_zero S hμ (tendsto_nhds_unique hc hzero)

end Muskat.Two
