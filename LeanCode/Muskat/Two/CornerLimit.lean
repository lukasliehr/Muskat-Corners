module

public import Muskat.Two.CornerGrowth
public import Muskat.Two.LocalWinding
public import Muskat.Two.RoundDistortion
public import Muskat.Two.Wedge

@[expose] public section

/-! Compactness at graph corners. Normalized subsequences solve the actual
two-phase cone system, grow polynomially, and have winding one on every
centered circle. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem wedge_blowup_at_point {g : ℝ → ℝ} {x p q : ℝ}
    (hleft : Tendsto (fun r => (g x-g (x-r))/r) (𝓝[>] 0) (𝓝 p))
    (hright : Tendsto (fun r => (g (x+r)-g x)/r) (𝓝[>] 0) (𝓝 q))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => (g (x+r n*y)-g x)/r n) atTop (𝓝 (wedge p q y)) := by
  have ht (a : ℝ) (ha : 0 < a) : Tendsto (fun n => r n*a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (by simpa only [zero_mul] using hlim.mul_const a) (.of_forall fun n => mul_pos (hr n) ha)
  rcases lt_trichotomy y 0 with hy|rfl|hy
  · rw [wedge,if_pos hy]
    apply ((hleft.comp (ht (-y) (neg_pos.mpr hy))).mul_const y).congr
    intro n
    change (g x-g (x-r n*(-y)))/(r n*(-y))*y = _
    rw [mul_neg,sub_neg_eq_add]; field_simp [hy.ne,(hr n).ne']; ring
  · simp [wedge]
  · rw [wedge,if_neg hy.not_gt]
    apply ((hright.comp (ht y hy)).mul_const y).congr
    intro n
    change (g (x+r n*y)-g x)/(r n*y)*y = _
    field_simp [hy.ne',(hr n).ne']

theorem cone_viscosity_tendsto {g : ℝ → ℝ} {x p q l h : ℝ} {r : ℕ → ℝ} (hr : ∀ n, 0 < r n)
    (hlim : ∀ y, Tendsto (fun n => (g (x+r n*y)-g x)/r n) atTop (𝓝 (wedge p q y))) :
    ∀ᵐ z : ℂ, Tendsto (fun n => phaseValue g l h (zoom (apex g x) (r n) z)) atTop (𝓝 (phaseValue (wedge p q) l h z)) := by
  let f (n : ℕ) (y : ℝ) := (g (x+r n*y)-g x)/r n
  have eq (n z) : phaseValue g l h (zoom (apex g x) (r n) z) = phaseValue (f n) l h z := by
    simp only [phaseValue,zoom,apex,Complex.add_im,Complex.add_re,Complex.smul_re,Complex.smul_im,smul_eq_mul]
    have he : z.im < f n z.re ↔ g x+r n*z.im < g (x+r n*z.re) := by
      dsimp only [f]; rw [lt_div_iff₀ (hr n),mul_comm z.im]; constructor <;> intro H <;> linarith
    simp only [he]
  simpa only [eq] using ae_phaseValue_tendsto (wedge_continuous p q) hlim l h

/-- All analytic and topological conclusions required of a normalized
entire cone tangent, stated in the unrotated physical graph coordinates. -/
structure IsConeTangent (p q l h : ℝ) (W : ℂ → ℂ) : Prop where
  continuous : Continuous W
  zero : W 0 = 0
  amplitude : coordinateAmplitude W 0 1 = 1
  nonzero : ∀ z ≠ 0, W z ≠ 0
  polynomial : ∃ (C : ℝ) (k : ℕ), ∀ z, 1 ≤ ‖z‖ → ‖W z‖ ≤ C*‖z‖^k
  gradient : ∃ G : ℂ → ℂ, WeakSpatialGradient (fun z => (W z).re) G ∧
    WeakSpatialGradient (fun z => (W z).im) (conjugateGradient (phaseValue (wedge p q) l h) G)
  winding : ∀ R > 0, windingNumber (diskBoundaryCurve W continuous 0 R) 0 = 1

theorem circle_closed (F : ℂ → ℂ) (hF : Continuous F) (c : ℂ) (R : ℝ) :
    diskBoundaryCurve F hF c R 0 = diskBoundaryCurve F hF c R 1 := by
  change F (circleMap c _ (2*Real.pi*(0:ℝ)-Real.pi)) = F (circleMap c _ (2*Real.pi*(1:ℝ)-Real.pi))
  congr 1
  have hh := (periodic_circleMap c R) (-Real.pi)
  rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hh
  simpa only [mul_zero,zero_sub,mul_one,show 2*Real.pi-Real.pi=Real.pi by ring] using hh.symm

theorem coordinateLimit {I : Set ℝ} {S : TwoFluid I} {t : I} (H : HydraulicState S t)
    (home : IsHomeomorph H.point) {A : ℝ} (hA : 0 < A) (round : WeakRoundBound H.point A)
    (degree : RadialDegreeLaw H.point H.point_continuous (hydraulicJacobian S t))
    (whole : WholeRadialLaw H.point (hydraulicJacobian S t)) {x p q : ℝ}
    (hleft : Tendsto (fun r => (S.f t x-S.f t (x-r))/r) (𝓝[>] 0) (𝓝 p))
    (hright : Tendsto (fun r => (S.f t (x+r)-S.f t x)/r) (𝓝[>] 0) (𝓝 q))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (W : ℂ → ℂ), StrictMono s ∧ IsConeTangent p q S.μLower S.μUpper W ∧
      TendstoLocallyUniformly (fun n => normalizedCornerMap H.point (apex (S.f t) x) (r (s n))) W atTop := by
  let B := home.homeomorph H.point
  let vtx := apex (S.f t) x
  let M (n : ℕ) := coordinateAmplitude H.point vtx (r n)
  let F (n : ℕ) := normalizedCornerMap H.point vtx (r n)
  let D (n : ℕ) (z : ℂ) := (r n/M n) • hydraulicGradient S t (zoom vtx (r n) z)
  let c (n : ℕ) (z : ℂ) := viscosityAt S t (zoom vtx (r n) z)
  let m := phaseValue (wedge p q) S.μLower S.μUpper
  let u (n : ℕ) (z : ℂ) := (H.stream (zoom vtx (r n) z)-H.stream vtx)/M n
  let v (n : ℕ) (z : ℂ) := (H.conjugate (zoom vtx (r n) z)-H.conjugate vtx)/M n
  have hf (n z) : F n z = (⟨u n z,v n z⟩ : ℂ) := by
    apply Complex.ext <;> simp only [F,normalizedCornerMap,u,v,HydraulicState.point,Complex.smul_re,Complex.smul_im,
      Complex.sub_re,Complex.sub_im,smul_eq_mul,inv_mul_eq_div,M]
  have cF (n) : Continuous (F n) := normalizedCornerMap_continuous home.continuous _ _
  have cu (n) : Continuous (u n) := ((H.stream_cont.comp (zoom_cont vtx (r n))).sub continuous_const).div_const _
  have cv (n) : Continuous (v n) := ((H.conjugate_cont.comp (zoom_cont vtx (r n))).sub continuous_const).div_const _
  have hw (n) : WeakSpatialGradient (u n) (D n) := H.stream_gradient.zoom_normalize vtx (hr n) (H.stream vtx) (M n)
  have he (n) : (fun z => (r n/M n) • conjugateGradient (viscosityAt S t) (hydraulicGradient S t) (zoom vtx (r n) z)) =
      conjugateGradient (c n) (D n) := by
    funext z; simp only [conjugateGradient,c,D,mul_smul_comm,smul_comm (r n/M n)]
  have hv (n) : WeakSpatialGradient (v n) (conjugateGradient (c n) (D n)) := he n ▸ H.conjugate_gradient.zoom_normalize vtx (hr n) (H.conjugate vtx) (M n)
  have hC (n) : ConductiveGradient (c n) (D n) := H.stream_equation.zoom_normalize vtx (hr n) (M n)
  have hI (n) : ConductiveGradient (fun z => (c n z)⁻¹) (conjugateGradient (c n) (D n)) := he n ▸ H.conjugate_equation.zoom_normalize vtx (hr n) (M n)
  have hme (n) : Measurable (c n) := (viscosityAt_measurable S t.property).comp (zoom_cont vtx (r n)).measurable
  have cm : Measurable m := measurable_phase (wedge_continuous p q) _ _
  have h1 := lt_min S.viscosities.1 S.viscosities.2
  have h2 := S.viscosities.1.trans_le (le_max_left S.μLower S.μUpper)
  have hphase : ∀ᵐ z : ℂ, Tendsto (fun n => c n z) atTop (𝓝 (m z)) := cone_viscosity_tendsto hr
    (wedge_blowup_at_point hleft hright hr hlim)
  obtain ⟨k,hk⟩ := WeakRoundBound.normalized_polynomial (F := B) round hA
  have hB (K : Set ℂ) (hK : IsCompact K) : ∃ C : ℝ, ∀ n z, z ∈ K → |u n z|+|v n z| ≤ C := by
    obtain ⟨R,_,hR⟩ := hK.isBounded.exists_pos_norm_lt
    let T := max 1 R
    refine ⟨2*(2^k*T^k),?_⟩
    intro n z hz
    have H := hk vtx (hr n) T (le_max_left ..) z (mem_closedBall_zero_iff.mpr ((hR z hz).le.trans (le_max_right ..)))
    change ‖F n z‖ ≤ _ at H
    have h₁ := Complex.abs_re_le_norm (F n z)
    have h₂ := Complex.abs_im_le_norm (F n z)
    rw [hf n z] at h₁ h₂ H
    linarith
  obtain ⟨s,w,q',G,hs,cw,cq,hwlim,hqlim,_,hG,hqG,_⟩ := conjugate_compactness h1 h2 cu cv hw hv hC hI hme cm
    (fun n z => phase_range _ _ _ _) hphase hB
  let W (z : ℂ) : ℂ := ⟨w z,q' z⟩
  have cW : Continuous W := Complex.equivRealProdCLM.symm.continuous.comp (cw.prodMk cq)
  have hcoord := Complex.equivRealProdCLM.symm.lipschitzWith.uniformContinuous.comp_tendstoLocallyUniformly (hwlim.prodMk hqlim)
  have hc : TendstoLocallyUniformly (F ∘ s) W atTop := by
    change TendstoLocallyUniformly (fun n z => (⟨u (s n) z,v (s n) z⟩ : ℂ)) W atTop at hcoord
    exact (show F ∘ s = (fun n z => (⟨u (s n) z,v (s n) z⟩ : ℂ)) from funext fun n => funext (hf (s n))) ▸ hcoord
  have hpoint (z : ℂ) := (hc.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have H0 : W 0=0 := tendsto_nhds_unique (hpoint 0) (by simp only [Function.comp_apply,F,normalizedCornerMap_zero]; exact tendsto_const_nhds)
  have Hamp : coordinateAmplitude W 0 1=1 := by
    have h := coordinateAmplitude_tendsto (fun n => cF (s n)) cW hc 0 1
    apply tendsto_nhds_unique h
    apply tendsto_const_nhds.congr
    intro n
    change 1 = coordinateAmplitude (normalizedCornerMap H.point vtx (r (s n))) 0 1
    rw [normalizedCornerMap_amplitude home.continuous vtx (hr (s n)) zero_le_one,mul_one,
      div_self (coordinateAmplitude_pos home.continuous home.bijective.1 _ (hr _)).ne']
  have hδ (R : ℝ) (hR : 0 < R) : ∃ δ > 0, ∀ n z, z ∈ sphere (0:ℂ) R → δ ≤ ‖F n z‖ := by
    obtain ⟨δ,hδ,hl⟩ := WeakRoundBound.normalized_sphere_lower (F := B) round hA hR
    exact ⟨δ,hδ,fun n => hl vtx (hr n)⟩
  refine ⟨s,W,hs,⟨cW,H0,Hamp,?_,?_,⟨G,hG,hqG⟩,?_⟩,hc⟩
  · intro z hz
    obtain ⟨δ,hp,hδ⟩ := hδ ‖z‖ (norm_pos_iff.mpr hz)
    exact norm_pos_iff.mp (hp.trans_le (ge_of_tendsto (hpoint z).norm (.of_forall fun n => hδ (s n) z (by simp))))
  · refine ⟨2^k,k,fun z hz => le_of_tendsto (hpoint z).norm (.of_forall fun n => ?_)⟩
    exact hk vtx (hr (s n)) _ hz z (by simp)
  · intro R hR
    obtain ⟨δ,hp,hδ⟩ := hδ R hR
    have hl := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp hc _ (isCompact_sphere (0:ℂ) R)) δ hp
    obtain ⟨n,hn⟩ := hl.exists
    have homeWind := winding_at_image home degree whole vtx (mul_pos (hr (s n)) hR)
    have D := winding_normalized home vtx (hr (s n)) hR homeWind
    have Eq := windingNumber_eq_of_dist_lt (circle_closed (F (s n)) (cF (s n)) 0 R) (circle_closed W cW 0 R) (q := (0:ℂ)) (fun v => by
      let z := circleMap (0:ℂ) R (2*Real.pi*(v:ℝ)-Real.pi)
      have hz : z ∈ sphere (0:ℂ) R := by simpa only [abs_of_pos hR] using circleMap_mem_sphere' (0:ℂ) R (2*Real.pi*(v:ℝ)-Real.pi)
      change ‖W z-F (s n) z‖ < ‖F (s n) z-0‖
      rw [← dist_eq_norm,sub_zero]
      exact (hn z hz).trans_le (hδ (s n) z hz))
    exact Eq.symm.trans D

/-- Every positive sequence of scales shrinking to a corner of the actual
hydraulic coordinate admits a normalized entire tangent satisfying all
the weak, growth, and degree-one cone hypotheses. -/
theorem hydraulicCornerLimit {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I}
    {x p q : ℝ} (hleft : Tendsto (fun r => (S.f t x-S.f t (x-r))/r) (𝓝[>] 0) (𝓝 p))
    (hright : Tendsto (fun r => (S.f t (x+r)-S.f t x)/r) (𝓝[>] 0) (𝓝 q))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hlim : Tendsto r atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (W : ℂ → ℂ), StrictMono s ∧ IsConeTangent p q S.μLower S.μUpper W ∧
      TendstoLocallyUniformly (fun n => normalizedCornerMap (hydraulicCoordinate S hμ t) (apex (S.f t) x) (r (s n))) W atTop := by
  let H := hydraulicState S hμ t
  obtain ⟨A,hA,hround⟩ := hydraulic_round_bound hμ
  have he := hydraulic_radial_degree H
  exact coordinateLimit H (hydraulicHomeomorph hμ H) (zero_lt_one.trans_le hA) (hround H) he
    (wholeRadialLaw_of_degree (hydraulicProper hμ H) he (hydraulicWinding hμ H)) hleft hright hr hlim

end Muskat.Two
