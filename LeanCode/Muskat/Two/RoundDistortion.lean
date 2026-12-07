module

public import Muskat.Two.RadialJacobian
public import Muskat.Two.CrossingCapacity
public import Muskat.Two.DistortionPaths
public import Muskat.Two.RoundIteration
public import Muskat.Two.FiberRadii

@[expose] public section

/-! # Uniform distortion of the physical hydraulic homeomorphisms -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof Real
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Two

theorem weak_round_of_energy {κ : ℝ} (hκ : 0 < κ) :
    ∃ A ≥ 1, ∀ {F : ℂ ≃ₜ ℂ} {D E : ℂ → ℂ} {J : ℂ → ℝ},
      WeakSpatialGradient (fun z => (F z).re) D → WeakSpatialGradient (fun z => (F z).im) E →
      LocallyIntegrable J volume → (∀ᵐ z ∂volume, 0 ≤ J z) →
      (∀ᵐ z ∂volume, ‖D z‖^2+‖E z‖^2 ≤ κ*J z) → WholeRadialLaw F J → WeakRoundBound F A := by
  obtain ⟨C,hC,cut⟩ := annular_capacity_cutoff
  obtain ⟨c,hc,capacity⟩ := crossing_capacity
  let A := exp (κ*C/c)
  have hA : 1 ≤ A := Real.one_le_exp (by positivity)
  refine ⟨A,hA,?_⟩
  intro F D E J hu hv hJ hpos hD whole x y z hyz
  let r := dist z x
  let l := dist (F z) (F x)
  let L := dist (F y) (F x)
  by_cases near : L ≤ l
  · exact near.trans (le_mul_of_one_le_left dist_nonneg hA)
  have hlL : l < L := lt_of_not_ge near
  have hr : 0 < r := by
    by_contra! h
    have hex : z=x := dist_eq_zero.mp (le_antisymm h dist_nonneg)
    have hxy : y=x := dist_eq_zero.mp (le_antisymm (hyz.trans (show dist z x ≤ 0 from h)) dist_nonneg)
    simp [l,L,hex,hxy] at hlL
  have hl : 0 < l := dist_pos.mpr (F.injective.ne (dist_pos.mp hr))
  obtain ⟨θ,hθ,zero,one,hb,hE⟩ := cut hl hlL
  let f := radialScalar θ (F x)
  let w := f ∘ F
  let V := chainGradient f F D E
  have cs : ContDiff ℝ 1 f := (radialScalar_smooth hθ _).of_le (by decide)
  have hw : WeakSpatialGradient w V := weakChain F.continuous hu hv cs
  let Z := (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addLeft x)
  let G := Z.trans F
  have hZ (w : ℂ) : Z w = zoom x r w := rfl
  have hG₀ : G 0 = F x := by change F (zoom x r 0) = _; simp [zoom]
  let yy := (y-x)/(r:ℂ)
  let zz := (z-x)/(r:ℂ)
  have map' (v : ℂ) : Z ((v-x)/(r:ℂ))=v := by
    rw [hZ]; simp only [zoom,Complex.real_smul]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']; abel
  have hy : ‖yy‖ ≤ 1 := by
    rw [show ‖yy‖ = dist y x/r by simp [yy,dist_eq_norm,abs_of_pos hr],div_le_one hr]; exact hyz
  have hz : ‖zz‖=1 := by simp [zz,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,← dist_eq_norm, r, hr.ne']
  have hGy : G yy = F y := congrArg F (map' y)
  have hGz : G zz = F z := congrArg F (map' z)
  have H := round_distortion_hits G hy hz (by rw [hGy,hG₀]; exact hl.trans hlL)
  let ws (z : ℂ) := w (zoom x r z)
  let Ds (z : ℂ) := r • V (zoom x r z)
  have hws : WeakSpatialGradient ws Ds := by simpa only [sub_zero,div_one] using hw.zoom_normalize x hr 0 1
  have cws : Continuous ws := ((cs.continuous.comp F.continuous).comp (zoom_cont x r))
  have hcap := capacity hws cws hy (by
    intro k hk; obtain ⟨p,hp,hℓ⟩ := H.1 k hk
    refine ⟨p,hp,zero _ ?_⟩
    rw [hG₀,hGz] at hℓ
    have H := (sq_le_sq₀ dist_nonneg hl.le).mpr hℓ
    rw [dist_eq_norm (G p) (F x)] at H
    exact H) (by
    intro k hk; obtain ⟨p,hp,hℓ⟩ := H.2 k hk
    refine ⟨p,hp,one _ ?_⟩
    rw [hG₀,hGy] at hℓ
    have H := (sq_le_sq₀ (hl.trans hlL).le dist_nonneg).mpr hℓ
    rw [dist_eq_norm (G p) (F x)] at H
    exact H)
  change c ≤ diskEnergy (fun z => r • V (zoom x r z)) 0 4 at hcap
  rw [diskEnergy_zoom_at V x hr] at hcap
  have cd (t : ℝ) (ht : t ≤ l^2) : deriv θ t=0 := by
    have hm : IsLocalMin θ t := Eventually.of_forall (fun u => (zero _ ht) ▸ (hb u).1)
    exact hm.deriv_eq_zero
  have cf (t : ℝ) (ht : L^2 ≤ t) : deriv θ t=0 := by
    have hm : IsLocalMax θ t := Eventually.of_forall (fun u => (one _ ht) ▸ (hb u).2)
    exact hm.deriv_eq_zero
  have hz' : (fun t => 4*t*(deriv θ t)^2) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [Iio_mem_nhds (sq_pos_of_pos hl)] with t ht; simp [cd t (le_of_lt (show t<l^2 from ht))]
  have eBound := radialChain_disk_energy F.isHomeomorph.isProperMap hu hv hJ hpos hκ.le hD whole (F x)
    θ hθ L (hl.trans hlL) hz' (fun t ht => by simp [cf t ht]) x (r*4)
  have hlog : 0 < log (L/l) := log_pos ((one_lt_div hl).mpr hlL)
  have hbound := hcap.trans (eBound.trans (mul_le_mul_of_nonneg_left hE hκ.le))
  have hlog' : log (L/l) ≤ κ*C/c := by
    rw [le_div_iff₀ hc]
    have HH : c ≤ κ*C/log (L/l) := hbound.trans_eq (by ring)
    linarith [(le_div_iff₀ hlog).mp HH]
  have Hrat : L/l ≤ A := (Real.exp_log (div_pos (hl.trans hlL) hl)).symm.trans_le (Real.exp_le_exp.mpr hlog')
  exact (div_le_iff₀ hl).mp Hrat

theorem hydraulicHomeomorph {J : Set ℝ} {S : TwoFluid J} (hμ : S.μLower ≠ S.μUpper) {t : J} (H : HydraulicState S t) :
    IsHomeomorph H.point := hydraulicHomeomorph_of_degree hμ H (hydraulic_radial_degree H)

theorem hydraulic_round_bound {J : Set ℝ} {S : TwoFluid J} (hμ : S.μLower ≠ S.μUpper) :
    ∃ A ≥ 1, ∀ {t : J} (H : HydraulicState S t), WeakRoundBound H.point A := by
  obtain ⟨A,hA,H⟩ := weak_round_of_energy (hydraulicDistortion_pos S)
  refine ⟨A,hA,?_⟩
  intro t W
  let F := (hydraulicHomeomorph hμ W).homeomorph W.point
  have whole := wholeRadialLaw_of_degree (hydraulicProper hμ W) (hydraulic_radial_degree W) (hydraulicWinding hμ W)
  exact H (F := F) W.stream_gradient W.conjugate_gradient (hydraulicJacobian_locallyIntegrable W)
    ((hydraulicJacobian_positive hμ W).mono fun _ hz => hz.le) (ae_of_all _ (hydraulic_distortion_bound S t)) whole

end Muskat.Two
