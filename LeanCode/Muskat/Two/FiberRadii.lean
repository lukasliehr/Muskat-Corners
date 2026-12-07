module

public import Muskat.Two.FiberEnergy
public import Muskat.Two.CircleCapacity
public import Muskat.Two.HydraulicWinding

@[expose] public section

/-! Vanishing capacity of finite-distortion fibers, separation by source
circles, and the degree-one homeomorphism assembly. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem fiberSeparatingRadii {F : ℂ → ℂ} {D E : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsProperMap F)
    (hu : WeakSpatialGradient (fun z => (F z).re) D) (hv : WeakSpatialGradient (fun z => (F z).im) E)
    (hJ : LocallyIntegrable J volume) (hpos : ∀ᵐ z : ℂ, 0 < J z) {B : ℝ} (hB : 0 ≤ B)
    (distort : ∀ᵐ z : ℂ, ‖D z‖^2+‖E z‖^2 ≤ B*J z) (whole : WholeRadialLaw F J) :
    FiberSeparatingRadii F := by
  intro x q d hd
  by_contra! hbad
  let a := d/3
  let b := 2*d/3
  have ha : 0 < a := by dsimp only [a]; positivity
  have hb : a < b := by dsimp only [a,b]; linarith
  have hb' : b < d := by dsimp only [b]; linarith
  let K := closedBall x b
  let hK := isCompact_closedBall x b
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  let N (n : ℕ) := (n+1:ℝ)
  let W (n : ℕ) := radialScalar (capacityProfile (N n)) q ∘ F
  let G (n : ℕ) := chainGradient (radialScalar (capacityProfile (N n)) q) F D E
  have np (n) : 0 < N n := by dsimp only [N]; positivity
  have hs (n) := radialScalar_smooth (capacityProfile_smooth (np n)) q
  have cw (n) : Continuous (W n) := (hs n).continuous.comp hF.continuous
  have wg (n) : WeakSpatialGradient (W n) (G n) := weakChain hF.continuous hu hv ((hs n).of_le (m := 1) (by decide))
  have no := fiber_ae hF hJ hpos whole q
  have hL : Tendsto (fun n => ∫ z in K,(W n z)^2) atTop (𝓝 0) := by
    have H := tendsto_integral_of_dominated_convergence (μ := volume.restrict K)
      (F := fun n z => (W n z)^2) (f := fun _ => 0) (fun _ => (1:ℝ)) (fun n => ((cw n).pow 2).aestronglyMeasurable)
      (integrable_const _) (fun n => .of_forall fun z => by
        have h := capacityProfile_bounds (N n) (‖F z-q‖^2)
        change ‖capacityProfile (N n) (‖F z-q‖^2)^2‖ ≤ 1
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_one₀ h.1 h.2)
      (by
        filter_upwards [ae_restrict_of_ae (s := K) no] with z hz
        simpa only [W,N,Function.comp_apply,radialScalar,zero_pow (by decide : (2:ℕ)≠0)] using (capacityProfile_tendsto
          (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)))).pow 2)
    simpa only [integral_zero] using H
  obtain ⟨C,hC,hcap⟩ := capacityDensity_mass
  have hE (n) : diskEnergy (G n) x b ≤ B*(C/N n) :=
    (radialChain_disk_energy hF hu hv hJ (hpos.mono fun _ hz => hz.le) hB distort whole q (capacityProfile (N n))
      (capacityProfile_smooth (np n)) 1 zero_lt_one (by
        have hh := capacityDensity_near_zero (np n)
        rw [capacityDensity_small (np n) (Real.exp_pos _)] at hh
        exact hh) (by simpa only [capacityDensity,one_pow] using (fun s hs => capacityDensity_outer (np n) hs : ∀ s ≥ 1,capacityDensity (N n) s=0)) x b).trans
      (mul_le_mul_of_nonneg_left (hcap _ (np n)) hB)
  have he (n) : (b-a)*(2*Real.pi*a)/4 ≤ ringCost b*((∫ z in K,(W n z)^2)+B*(C/N n)) := by
    apply (circle_hit_energy (wg n) (cw n) x ha hb.le ?_).trans
    · exact mul_le_mul_of_nonneg_left (add_le_add_right (hE n) _) (by dsimp only [ringCost]; positivity)
    · intro r hr
      obtain ⟨z,hz,hf⟩ := hbad r ⟨ha.trans_le hr.1,hr.2.trans_lt hb'⟩
      refine ⟨z,hz,?_⟩
      change 1 ≤ |capacityProfile (N n) (‖F z-q‖^2)|
      rw [hf,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),capacityProfile_one (np n) (Real.exp_pos _).le,abs_one]
  have hNN : Tendsto N atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have H := ge_of_tendsto ((hL.add ((tendsto_const_nhds.div_atTop hNN (a := C)).const_mul B)).const_mul (ringCost b)) (.of_forall he)
  simp only [mul_zero,add_zero] at H
  exact (div_pos (mul_pos (sub_pos.mpr hb) (mul_pos Real.two_pi_pos ha)) (by norm_num : (0:ℝ)<4)).not_ge H

theorem hydraulicJacobian_locallyIntegrable {I : Set ℝ} {S : TwoFluid I} {t : I} (H : HydraulicState S t) :
    LocallyIntegrable (hydraulicJacobian S t) volume := by
  apply locallyIntegrable_iff.mpr
  intro K hK
  have hD := (H.stream_gradient.1 _ hK).2
  have bound := phase_range (S.f t) S.μLower S.μUpper
  have hl := lt_min S.viscosities.1 S.viscosities.2
  apply (hD.integrable_norm_pow (p := 2) (by norm_num)).bdd_mul (viscosityAt_measurable S t.property).aestronglyMeasurable (c := max S.μLower S.μUpper)
  exact .of_forall fun z => by
    rw [Real.norm_eq_abs,viscosityAt,abs_of_pos (hl.trans_le (bound z).1)]; exact (bound z).2

def hydraulicDistortion {I : Set ℝ} (S : TwoFluid I) := (1+(max S.μLower S.μUpper)^2)/min S.μLower S.μUpper

theorem hydraulicDistortion_pos {I : Set ℝ} (S : TwoFluid I) : 0 < hydraulicDistortion S :=
  div_pos (by positivity) (lt_min S.viscosities.1 S.viscosities.2)

theorem hydraulic_distortion_bound {I : Set ℝ} (S : TwoFluid I) (t : ℝ) (z : ℂ) :
    ‖hydraulicGradient S t z‖^2+‖conjugateGradient (viscosityAt S t) (hydraulicGradient S t) z‖^2 ≤
      hydraulicDistortion S * hydraulicJacobian S t z := by
  let l := min S.μLower S.μUpper
  let M := max S.μLower S.μUpper
  let m := viscosityAt S t z
  let D := hydraulicGradient S t z
  have he : l ≤ m ∧ m ≤ M := phase_range _ _ _ _
  have hl : 0 < l := lt_min S.viscosities.1 S.viscosities.2
  have hm := hl.trans_le he.1
  have H := (sq_le_sq₀ hm.le (hm.le.trans he.2)).mpr he.2
  change ‖D‖^2+‖m • (Complex.I*D)‖^2 ≤ ((1+M^2)/l)*(m*‖D‖^2)
  rw [norm_smul,norm_mul,Complex.norm_I,one_mul,Real.norm_eq_abs,abs_of_pos hm,mul_pow,← one_add_mul]
  have hcoeff : 1+m^2 ≤ (1+M^2)/l*m := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    exact (mul_le_mul_of_nonneg_right (by linarith : 1+m^2 ≤ 1+M^2) hl.le).trans (mul_le_mul_of_nonneg_left he.1 (by positivity))
  exact (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)).trans_eq (mul_assoc ..)

/-- The only analytic input to this version is the radial Jacobian identity
for the actual weak hydraulic coordinate. -/
theorem hydraulicHomeomorph_of_degree {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I} (H : HydraulicState S t)
    (degree : RadialDegreeLaw H.point H.point_continuous (hydraulicJacobian S t)) : IsHomeomorph H.point := by
  have proper := hydraulicProper hμ H
  have whole := wholeRadialLaw_of_degree proper degree (hydraulicWinding hμ H)
  have hJ := hydraulicJacobian_locallyIntegrable H
  have hp := hydraulicJacobian_positive hμ H
  have hs := fiberSeparatingRadii proper H.stream_gradient H.conjugate_gradient hJ hp (hydraulicDistortion_pos S).le
    (.of_forall (hydraulic_distortion_bound S t)) whole
  exact homeomorph_of_separating_radii proper hJ hp degree whole hs

end Muskat.Two
