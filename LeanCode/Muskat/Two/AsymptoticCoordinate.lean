module

public import Muskat.Two.FlatCoordinate
public import Muskat.Two.DilatedEnergy

@[expose] public section

/-! The normalized planar hydraulic coordinate has the flat, piecewise
linear tangent at infinity for every supplied unequal-viscosity slice. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem pair_bound_of_energy {l M : ℝ} (hl : 0 < l) (hM : 0 < M) {c : ℕ → ℂ → ℝ}
    (hm : ∀ n, Measurable (c n)) (he : ∀ n z, l ≤ c n z ∧ c n z ≤ M)
    {u v : ℕ → ℂ → ℝ} {D : ℕ → ℂ → ℂ} (hu : ∀ n, Continuous (u n)) (hv : ∀ n, Continuous (v n))
    (h0 : ∀ n, u n 0 = 0 ∧ v n 0 = 0) (hU : ∀ n, WeakSpatialGradient (u n) (D n))
    (hV : ∀ n, WeakSpatialGradient (v n) (conjugateGradient (c n) (D n))) (hC : ∀ n, ConductiveGradient (c n) (D n))
    (hI : ∀ n, ConductiveGradient (fun z => (c n z)⁻¹) (conjugateGradient (c n) (D n)))
    (hE : ∀ R ≥ 1, ∃ E, ∀ n, diskEnergy (D n) 0 R ≤ E) :
    ∀ K : Set ℂ, IsCompact K → ∃ A : ℝ, ∀ n z, z ∈ K → |u n z|+|v n z| ≤ A := by
  obtain ⟨B,hB,hvalue⟩ := normalized_value_bound hl hM
  obtain ⟨F,hF,hconj⟩ := normalized_value_bound (inv_pos.mpr hM) (inv_pos.mpr hl)
  intro K hK
  obtain ⟨R₀,hR₀,hsub⟩ := hK.isBounded.exists_pos_norm_lt
  let R := R₀+1
  have hR : 0 < R := by dsimp only [R]; positivity
  obtain ⟨E,hEn⟩ := hE (5*R) (by dsimp only [R]; linarith)
  refine ⟨B*Real.sqrt E+F*Real.sqrt (M^2*E),?_⟩
  intro n z hz
  have hpos (z) := hl.trans_le (he n z).1
  have hz' : z ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (by dsimp only [R]; linarith [hsub z hz])
  have h₁ := hvalue (hu n) (h0 n).1 (hU n) (hC n) (hm n) (he n) R hR z hz'
  have h₂ := hconj (hv n) (h0 n).2 (hV n) (hI n) (hm n).inv
    (fun z => ⟨inv_anti₀ (hpos z) (he n z).2,inv_anti₀ hl (he n z).1⟩) R hR z hz'
  have hg := diskEnergy_conjugate (hV n) (fun K hK => ((hU n).1 K hK).2)
    (M := M) (fun z => by rw [abs_of_pos (hpos z)]; exact (he n z).2) 0 (5*R)
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hEn n)) hB.le))
    (h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hg.trans (mul_le_mul_of_nonneg_left (hEn n) (sq_nonneg _)))) hF.le))

def HydraulicState.point {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (H : HydraulicState S t) (z : ℂ) : ℂ :=
  ⟨H.stream z,H.conjugate z⟩

def dilatedCoordinate (F : ℂ → ℂ) (r : ℝ) (z : ℂ) := r⁻¹ • F (zoom 0 r z)

theorem hydraulic_blowdown_subsequence {I : Set ℝ} {S : TwoFluid I} {t : I} (H : HydraulicState S t)
    {r : ℕ → ℝ} (hr : ∀ n, 1 ≤ r n) (hlarge : Tendsto r atTop atTop) :
    ∃ s : ℕ → ℕ, StrictMono s ∧ TendstoLocallyUniformly (fun n => dilatedCoordinate H.point (r (s n)))
      (flatCoordinate (hydraulicSlope S) S.μLower S.μUpper) atTop := by
  let a := dissipationExponent S
  let b := hydraulicSlope S
  let m := viscosityAt S t
  let l := min S.μLower S.μUpper
  let M := max S.μLower S.μUpper
  have hl : 0 < l := lt_min S.viscosities.1 S.viscosities.2
  have hM : 0 < M := S.viscosities.1.trans_le (le_max_left ..)
  have ha : a < 1 := (dissipation_cover S).choose_spec.2.1
  obtain ⟨P,hP,hE⟩ := (dissipation_cover S).choose_spec.2.2 t t.property
  let u (n : ℕ) (z : ℂ) := H.stream (zoom 0 (r n) z)/r n
  let v (n : ℕ) (z : ℂ) := H.conjugate (zoom 0 (r n) z)/r n
  let D (n : ℕ) (z : ℂ) := hydraulicGradient S t (zoom 0 (r n) z)
  let c (n : ℕ) (z : ℂ) := m (zoom 0 (r n) z)
  let flat := flatConductivity S.μLower S.μUpper
  have hrp (n) : 0 < r n := zero_lt_one.trans_le (hr n)
  have hw (n) : WeakSpatialGradient (u n) (D n) := by
    simpa only [sub_zero,div_self (hrp n).ne',one_smul] using H.stream_gradient.zoom_normalize 0 (hrp n) 0 (r n)
  have hv (n) : WeakSpatialGradient (v n) (conjugateGradient (c n) (D n)) := by
    change WeakSpatialGradient (v n) (fun z => conjugateGradient (viscosityAt S t) (hydraulicGradient S t) (zoom 0 (r n) z))
    simpa only [v,sub_zero,div_self (hrp n).ne',one_smul] using H.conjugate_gradient.zoom_normalize 0 (hrp n) 0 (r n)
  have hC (n) : ConductiveGradient (c n) (D n) := by
    simpa only [div_self (hrp n).ne',one_smul] using H.stream_equation.zoom_normalize 0 (hrp n) (r n)
  have hI (n) : ConductiveGradient (fun z => (c n z)⁻¹) (conjugateGradient (c n) (D n)) := by
    change ConductiveGradient (fun z => (c n z)⁻¹) (fun z => conjugateGradient (viscosityAt S t) (hydraulicGradient S t) (zoom 0 (r n) z))
    simpa only [c,m,div_self (hrp n).ne',one_smul] using H.conjugate_equation.zoom_normalize 0 (hrp n) (r n)
  have cu (n) : Continuous (u n) := (H.stream_cont.comp (zoom_cont 0 (r n))).div_const _
  have cv (n) : Continuous (v n) := (H.conjugate_cont.comp (zoom_cont 0 (r n))).div_const _
  have h0 (n) : u n 0 = 0 ∧ v n 0 = 0 := by simp [u,v,zoom,H.stream_zero,H.conjugate_zero]
  have hc (n) : Measurable (c n) := (viscosityAt_measurable S t.property).comp (zoom_cont 0 (r n)).measurable
  have he (n z) : l ≤ c n z ∧ c n z ≤ M := phase_range _ _ _ _
  have hres (R : ℝ) (hR : 1 ≤ R) (n) : diskEnergy (D n-horizontalField b) 0 R ≤ ((P/l)*R^(2*a))*(r n)^(2*a-2) :=
    scaled_residual_estimate (fun R hR => diskEnergy_physical t.property H hE hR) (hr n) hR
  have hdisk (R : ℝ) (hR : 1 ≤ R) : ∃ E, ∀ n, diskEnergy (D n) 0 R ≤ E := by
    refine ⟨2*((P/l)*R^(2*a))+2*volume.real (closedBall (0:ℂ) R)*b^2,?_⟩
    intro n
    apply (diskEnergy_add_affine b ((hw n).1 _ (isCompact_closedBall ..)).2).trans
    apply add_le_add_left
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact (hres R hR n).trans (mul_le_of_le_one_right (by positivity) (Real.rpow_le_one_of_one_le_of_nonpos (hr n) (by linarith)))
  have hb := pair_bound_of_energy hl hM hc he cu cv h0 hw hv hC hI hdisk
  obtain ⟨B,hg⟩ := S.bounded
  have hphase : ∀ᵐ z : ℂ, Tendsto (fun n => c n z) atTop (𝓝 (flat z)) := phase_zoom_tendsto (hg t t.property) hrp hlarge _ _
  obtain ⟨s,w,q,G,hs,cw,cq,hwlim,hqlim,hweak,hG,hqG,_⟩ := conjugate_compactness hl hM cu cv hw hv hC hI hc
    (measurable_phase continuous_const _ _) he hphase hb
  have hzero := (hweak.sub_fixed (fun n K hK => ((hw (s n)).1 K hK).2)
    (fun K hK => horizontalField_memLp b hK)).ae_zero_of_energy
    (fun n K hK => (((hw (s n)).1 K hK).2).sub (horizontalField_memLp b hK)) (by
      intro R hR
      have ht := ((tendsto_rpow_neg_atTop (show 0 < 2-2*a by linarith)).comp (hlarge.comp hs.tendsto_atTop)).const_mul ((P/l)*R^(2*a))
      apply squeeze_zero' (.of_forall fun _ => diskEnergy_nonneg ..) (.of_forall fun n => hres R hR (s n))
      simpa only [Function.comp_apply,neg_sub,mul_zero] using ht)
  have hG₀ : G =ᵐ[volume] horizontalField b := hzero.mono fun z hz => sub_eq_zero.mp hz
  have hzeros : w 0 = 0 ∧ q 0 = 0 := by
    constructor
    · apply tendsto_nhds_unique ((hwlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ 0))
      simpa only [Function.comp_apply,(h0 _).1] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · apply tendsto_nhds_unique ((hqlim.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ 0))
      simpa only [Function.comp_apply,(h0 _).2] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have eq := flatCoordinate_unique S.viscosities.1 S.viscosities.2 cw cq hG hqG hG₀ hzeros
  have hcoord := Complex.equivRealProdCLM.symm.lipschitzWith.uniformContinuous.comp_tendstoLocallyUniformly (hwlim.prodMk hqlim)
  have heq (n z) : dilatedCoordinate H.point (r (s n)) z = (⟨u (s n) z,v (s n) z⟩ : ℂ) := by
    apply Complex.ext <;> simp only [dilatedCoordinate,HydraulicState.point,u,v,Complex.smul_re,Complex.smul_im,smul_eq_mul,inv_mul_eq_div]
  refine ⟨s,hs,?_⟩
  change TendstoLocallyUniformly (fun n z => (⟨u (s n) z,v (s n) z⟩ : ℂ)) (fun z => (⟨w z,q z⟩ : ℂ)) atTop at hcoord
  have e₁ : (fun n => dilatedCoordinate H.point (r (s n))) = (fun n z => (⟨u (s n) z,v (s n) z⟩ : ℂ)) := funext (fun n => funext (heq n))
  rw [e₁,← funext eq]; exact hcoord

/-- The hydraulic coordinate at infinity is the flat piecewise linear
coordinate, with convergence uniform on every compact plane set. -/
theorem asymptoticCoordinate {I : Set ℝ} {S : TwoFluid I} {t : I} (H : HydraulicState S t) :
    TendstoLocallyUniformly (dilatedCoordinate H.point)
      (flatCoordinate (hydraulicSlope S) S.μLower S.μUpper) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  by_contra hn
  have freq := Filter.not_eventually.mp hn
  obtain ⟨r,hr,hfail⟩ := exists_seq_forall_of_frequently
    (freq.and_eventually (eventually_ge_atTop (1:ℝ)))
  obtain ⟨s,hs,h⟩ := hydraulic_blowdown_subsequence H (fun n => (hfail n).2) hr
  have hh := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp h K hK) ε hε
  obtain ⟨n,hn⟩ := hh.exists
  exact (hfail (s n)).1 hn

end Muskat.Two
