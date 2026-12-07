module

public import Muskat.Analysis.RadialDegree

@[expose] public section

/-! The whole-plane area identity and the topological degree argument for
a proper map whose fibers can be separated by source circles. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

def WholeRadialLaw (F : ℂ → ℂ) (J : ℂ → ℝ) :=
  ∀ q : ℂ, ∀ (ρ : ℝ), 0 < ρ → ∀ h : ℝ → ℝ, ContDiff ℝ ∞ h → (h =ᶠ[𝓝 0] fun _ => h 0) →
    (∀ s ≥ ρ^2, h s = 0) → (∫ z, h (‖F z-q‖^2)*J z) = ∫ z : ℂ,h (‖z‖^2)

theorem wholeRadialLaw_of_degree {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F)
    (degree : RadialDegreeLaw F hF.continuous J)
    (wind : ∀ q : ℂ, ∀ᶠ R : ℝ in atTop, windingNumber (diskBoundaryCurve F hF.continuous 0 R) q = 1) :
    WholeRadialLaw F J := by
  intro q ρ hρ h ch h0 hs
  obtain ⟨B,hBpos,hB⟩ := (hF.isCompact_preimage (isCompact_closedBall q ρ)).isBounded.exists_pos_norm_lt
  obtain ⟨R,hR,hw⟩ := ((eventually_gt_atTop B).and (wind q)).exists
  have hh (z : ℂ) (hz : R ≤ ‖z‖) : ρ < ‖F z-q‖ := by
    by_contra! h
    exact (hB z (show F z ∈ closedBall q ρ from mem_closedBall.mpr ((dist_eq_norm (F z) q).symm ▸ h))).not_ge (hR.le.trans hz)
  have he := degree 0 R (hBpos.trans hR) q ρ hρ h ch h0 hs (fun z hz => hh z (by simpa only [mem_sphere,dist_zero_right] using (show dist z 0 = R from hz).ge))
  rw [hw,Int.cast_one,one_mul] at he
  rw [← he]
  symm
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  have hNz := hh z (le_of_not_ge (mt mem_closedBall_zero_iff.mpr hz))
  rw [hs _ ((sq_le_sq₀ hρ.le (norm_nonneg _)).mpr hNz.le),zero_mul]

def radialBump (ρ : ℝ) (s : ℝ) := Real.smoothTransition (2-2*s/ρ^2)

theorem radialBump_smooth (ρ : ℝ) : ContDiff ℝ ∞ (radialBump ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))

theorem radialBump_zero {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : ρ^2 ≤ s) : radialBump ρ s = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have hh := (le_div_iff₀ (sq_pos_of_pos hρ)).mpr (show 2*ρ^2 ≤ 2*s by linarith)
  linarith

theorem radialBump_one {ρ : ℝ} (hρ : 0 < ρ) {s : ℝ} (hs : s ≤ ρ^2/2) : radialBump ρ s = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have hh := (div_le_one (sq_pos_of_pos hρ)).mpr (show 2*s ≤ ρ^2 by linarith)
  linarith

theorem radialBump_const {ρ : ℝ} (hρ : 0 < ρ) : radialBump ρ =ᶠ[𝓝 0] fun _ => radialBump ρ 0 :=
  (eventually_lt_nhds (half_pos (sq_pos_of_pos hρ))).mono fun _ hs => (radialBump_one hρ hs.le).trans (radialBump_one hρ (by positivity)).symm

theorem radialProduct_integrable {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F) (hJ : LocallyIntegrable J volume)
    (q : ℂ) {ρ : ℝ} (hρ : 0 < ρ) {h : ℝ → ℝ} (ch : Continuous h) (hs : ∀ s ≥ ρ^2,h s = 0) :
    Integrable (fun z => h (‖F z-q‖^2)*J z) := by
  let K := F ⁻¹' closedBall q ρ
  have hK := hF.isCompact_preimage (isCompact_closedBall q ρ)
  have cH : Continuous (fun z => h (‖F z-q‖^2)) := ch.comp ((hF.continuous.sub continuous_const).norm.pow 2)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn cH.continuousOn
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
  · apply (hJ.integrableOn_isCompact hK).bdd_mul cH.aestronglyMeasurable (c := C)
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet] with z hz using hC z hz
  · intro z hz
    by_contra hn
    have hh : ρ < ‖F z-q‖ := lt_of_not_ge (fun hh => hn (mem_closedBall.mpr (show dist (F z) q ≤ ρ from (dist_eq_norm (F z) q).symm ▸ hh)))
    exact hz (show h (‖F z-q‖^2)*J z = 0 by rw [hs _ ((sq_le_sq₀ hρ.le (norm_nonneg _)).mpr hh.le),zero_mul])

theorem bump_disk_pos {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F) (hJ : LocallyIntegrable J volume)
    (hpos : ∀ᵐ z : ℂ, 0 < J z) (x : ℂ) {R ρ : ℝ} (hR : 0 < R) (hρ : 0 < ρ) :
    0 < ∫ z in closedBall x R,radialBump ρ (‖F z-F x‖^2)*J z := by
  let k := fun z => radialBump ρ (‖F z-F x‖^2)
  let K := closedBall x R
  let O := ball x R ∩ {z | 0 < k z}
  have ck : Continuous k := (radialBump_smooth ρ).continuous.comp ((hF.continuous.sub continuous_const).norm.pow 2)
  have ho : IsOpen O := isOpen_ball.inter (isOpen_lt continuous_const ck)
  have hx : x ∈ O := ⟨mem_ball_self hR,by change 0 < radialBump ρ (‖F x-F x‖^2); rw [sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),radialBump_one hρ (by positivity)]; exact zero_lt_one⟩
  have hi := radialProduct_integrable hF hJ (F x) hρ (radialBump_smooth ρ).continuous (fun _ hs => radialBump_zero hρ hs)
  have hn : ∀ᵐ z ∂volume.restrict K, 0 ≤ k z*J z := ae_restrict_of_ae (hpos.mono fun z hz => mul_nonneg (Real.smoothTransition.nonneg _) hz.le)
  by_contra! hz
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (hi.integrableOn (s := K))).mp (le_antisymm hz (integral_nonneg_of_ae hn))
  have no : ∀ᵐ z : ℂ, z ∉ O := by
    filter_upwards [(ae_restrict_iff' (s := K) measurableSet_closedBall).mp he,hpos] with z hz hpos
    exact fun h => (mul_pos h.2 hpos).ne' (hz (ball_subset_closedBall h.1))
  have hzero : volume O = 0 := by simpa only [ae_iff,not_not,setOf_mem_eq] using no
  exact (ho.measure_pos volume ⟨x,hx⟩).ne' hzero

theorem radialBump_mass_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < ∫ z : ℂ,radialBump ρ (‖z‖^2) := by
  let f := fun z : ℂ => radialBump ρ (‖z‖^2)
  have hc : Continuous f := (radialBump_smooth ρ).continuous.comp (continuous_norm.pow 2)
  have hK : HasCompactSupport f := HasCompactSupport.intro (isCompact_closedBall (0:ℂ) ρ) fun z hz => radialBump_zero hρ
    ((sq_le_sq₀ hρ.le (norm_nonneg _)).mpr ((lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)).le))
  apply (integral_pos_iff_support_of_nonneg (f := f) (fun _ => Real.smoothTransition.nonneg _) (hc.integrable_of_hasCompactSupport hK)).mpr
  apply hc.isOpen_support.measure_pos volume ⟨0,?_⟩
  change radialBump ρ (‖(0:ℂ)‖^2) ≠ 0
  rw [norm_zero,zero_pow (by decide : (2:ℕ)≠0),radialBump_one hρ (by positivity)]; exact one_ne_zero

theorem surjective_of_wholeRadial {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F) (hm : WholeRadialLaw F J) :
    Function.Surjective F := by
  intro q
  by_contra hn
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hF.isClosed_range.isOpen_compl q (show q ∈ (range F)ᶜ from hn)
  have he := hm q ρ hρ (radialBump ρ) (radialBump_smooth ρ) (radialBump_const hρ) (fun _ hs => radialBump_zero hρ hs)
  have hzero (z : ℂ) : radialBump ρ (‖F z-q‖^2)*J z=0 := by
    have hh : ρ ≤ ‖F z-q‖ := le_of_not_gt (fun hz => hball (mem_ball_iff_norm.mpr hz) (mem_range_self z))
    rw [radialBump_zero hρ ((sq_le_sq₀ hρ.le (norm_nonneg _)).mpr hh),zero_mul]
  simp only [hzero,integral_zero] at he
  exact (radialBump_mass_pos hρ).ne' he.symm

def FiberSeparatingRadii (F : ℂ → ℂ) :=
  ∀ x q : ℂ, ∀ d > 0, ∃ r ∈ Ioo (0:ℝ) d, ∀ z ∈ sphere x r, F z ≠ q

theorem target_radius {F : ℂ → ℂ} (cf : Continuous F) {x q : ℂ} {R : ℝ}
    (hR : 0 < R) (hne : ∀ z ∈ sphere x R, F z ≠ q) :
    ∃ d > 0, ∀ z ∈ sphere x R, d < ‖F z-q‖ := by
  have hn : (sphere x R).Nonempty := ⟨x+(R:ℂ),by simp [abs_of_pos hR]⟩
  obtain ⟨z,hz,hmin⟩ := (isCompact_sphere x R).exists_isMinOn hn ((cf.sub continuous_const).norm.continuousOn)
  have h := norm_pos_iff.mpr (sub_ne_zero.mpr (hne z hz))
  exact ⟨_,half_pos h,fun _ hy => (half_lt_self h).trans_le (hmin hy)⟩

theorem homeomorph_of_separating_radii {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F)
    (hJ : LocallyIntegrable J volume) (hpos : ∀ᵐ z : ℂ, 0 < J z)
    (degree : RadialDegreeLaw F hF.continuous J) (whole : WholeRadialLaw F J) (hsep : FiberSeparatingRadii F) :
    IsHomeomorph F := by
  apply isHomeomorph_iff_continuous_isClosedMap_bijective.mpr ⟨hF.continuous,hF.isClosedMap,?_,surjective_of_wholeRadial hF whole⟩
  intro x y he
  by_contra hn
  let d := dist x y/3
  have hxy := dist_pos.mpr hn
  have hd : 0 < d := by dsimp only [d]; positivity
  obtain ⟨r,hr,hbr⟩ := hsep x (F x) d hd
  obtain ⟨s,hs,hbs⟩ := hsep y (F x) d hd
  obtain ⟨u,hu,hu'⟩ := target_radius hF.continuous hr.1 hbr
  obtain ⟨v,hv,hv'⟩ := target_radius hF.continuous hs.1 hbs
  let ρ := min u v
  have hρ : 0 < ρ := lt_min hu hv
  let f := radialBump ρ
  let M := ∫ z : ℂ,f (‖z‖^2)
  let k (z : ℂ) := f (‖F z-F x‖^2)*J z
  have hM : 0 < M := radialBump_mass_pos hρ
  have H (z : ℂ) {R : ℝ} (hR : 0 < R) (hQ : F z = F x) (hbd : ∀ w ∈ sphere z R, ρ < ‖F w-F x‖) :
      M ≤ ∫ w in closedBall z R,k w := by
    let W := windingNumber (diskBoundaryCurve F hF.continuous z R) (F x)
    have D := degree z R hR (F x) ρ hρ f (radialBump_smooth ρ) (radialBump_const hρ) (fun _ hs => radialBump_zero hρ hs) hbd
    have hp := bump_disk_pos hF hJ hpos z hR hρ
    rw [hQ] at hp
    change (∫ w in closedBall z R,k w) = (W:ℝ)*M at D
    change 0 < ∫ w in closedBall z R,k w at hp
    rw [D] at hp ⊢
    have hp' : (0:ℝ) < W := pos_of_mul_pos_left hp hM.le
    have hi : (1:ℤ) ≤ W := by exact_mod_cast (show (0:ℤ) < W by exact_mod_cast hp')
    exact le_mul_of_one_le_left hM.le (by exact_mod_cast hi)
  have hx := H x hr.1 rfl (fun z hz => (min_le_left u v).trans_lt (hu' z hz))
  have hy := H y hs.1 he.symm (fun z hz => (min_le_right u v).trans_lt (hv' z hz))
  have hdis : Disjoint (closedBall x r) (closedBall y s) := by
    apply disjoint_left.mpr
    intro w hw hw'
    have h₁ := mem_closedBall.mp hw; have h₂ := mem_closedBall.mp hw'
    dsimp only [d] at hr hs; rw [dist_comm w x] at h₁
    linarith [dist_triangle x w y,hr.2,hs.2]
  have hi : Integrable k := radialProduct_integrable hF hJ _ hρ (radialBump_smooth ρ).continuous (fun _ hs => radialBump_zero hρ hs)
  have hnon : 0 ≤ᵐ[volume] k := hpos.mono fun _ hz => mul_nonneg (Real.smoothTransition.nonneg _) hz.le
  have uni := setIntegral_union hdis measurableSet_closedBall (hi.integrableOn (s := closedBall x r)) (hi.integrableOn (s := closedBall y s))
  have hle := setIntegral_mono_set (s := closedBall x r ∪ closedBall y s) (t := univ) hi.integrableOn
    (ae_restrict_of_ae hnon) (.of_forall fun z _ => mem_univ (z:ℂ))
  rw [uni,setIntegral_univ] at hle
  have hwhole : (∫ z,k z) = M := whole (F x) ρ hρ f (radialBump_smooth ρ) (radialBump_const hρ) (fun _ hs => radialBump_zero hρ hs)
  linarith

end Muskat.Two
