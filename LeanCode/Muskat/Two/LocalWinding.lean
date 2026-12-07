module

public import Muskat.Two.WholeRadial
public import Muskat.Two.NormalizedCornerMap

@[expose] public section

/-! Local orientation of a hydraulic coordinate and its rescaled maps,
derived from the whole-plane and disk radial area identities. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem winding_at_image {F : ℂ → ℂ} {J : ℂ → ℝ} (hF : IsHomeomorph F)
    (degree : RadialDegreeLaw F hF.continuous J) (whole : WholeRadialLaw F J)
    (c : ℂ) {R : ℝ} (hR : 0 < R) : windingNumber (diskBoundaryCurve F hF.continuous c R) (F c) = 1 := by
  let S := F '' ball c R
  have ho : IsOpen S := hF.isOpenMap _ isOpen_ball
  obtain ⟨d,hd,hB⟩ := Metric.isOpen_iff.mp ho (F c) (mem_image_of_mem _ (mem_ball_self hR))
  have hfar (z : ℂ) (hz : z ∉ ball c R) : d ≤ ‖F z-F c‖ := by
    by_contra! h
    obtain ⟨w,hw,eq⟩ := hB (mem_ball_iff_norm.mpr h)
    exact hz (hF.bijective.1 eq ▸ hw)
  let ρ := d/2
  have hp : 0 < ρ := half_pos hd
  let f := radialBump ρ
  let K := closedBall c R
  have hmass := degree c R hR (F c) ρ hp f (radialBump_smooth _) (radialBump_const hp) (fun _ hs => radialBump_zero hp hs)
    (fun z hz => (half_lt_self hd).trans_le (hfar z (by
      change ¬dist z c < R; rw [show dist z c = R from hz]; exact lt_irrefl _)))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun z hz => by
    have h := hfar z (fun h => hz (ball_subset_closedBall h))
    change f (‖F z-F c‖^2)*J z=0
    rw [show f (‖F z-F c‖^2) = 0 from radialBump_zero hp ((sq_le_sq₀ hp.le (norm_nonneg _)).mpr ((half_lt_self hd).le.trans h)),zero_mul])] at hmass
  rw [whole (F c) ρ hp f (radialBump_smooth _) (radialBump_const hp) (fun _ hs => radialBump_zero hp hs)] at hmass
  have hpos : 0 < ∫ z : ℂ, f (‖z‖^2) := radialBump_mass_pos hp
  have H := (mul_right_cancel₀ hpos.ne' (hmass.symm.trans (one_mul _).symm))
  exact_mod_cast H

theorem winding_scale_increment {γ δ : C(unitInterval,ℂ)} {q b : ℂ} (hb : b ≠ 0)
    (he : ∀ s, δ s = b*(γ s-q)) (hγ : γ 0 = γ 1) (hne : ∀ s, γ s ≠ q) :
    windingNumber δ 0 = windingNumber γ q := by
  obtain ⟨L,hL⟩ := exists_isLogLiftOf (shiftedCurve γ q) (fun s => sub_ne_zero.mpr (hne s))
  let M := ContinuousMap.const unitInterval (Complex.log b) + L
  have hM : IsLogLiftOf M (shiftedCurve δ 0) := by
    intro s
    change Complex.exp (Complex.log b+L s) = δ s-0
    rw [Complex.exp_add,Complex.exp_log hb,hL s,he,sub_zero]
    rfl
  have H₁ := windingNumber_spec (γ := γ) hγ hne hL
  have H₂ := windingNumber_spec (γ := δ) (q := 0) (by rw [he,he,hγ]) (fun s => he s ▸ mul_ne_zero hb (sub_ne_zero.mpr (hne s))) hM
  change (Complex.log b+L 1)-(Complex.log b+L 0) = _ at H₂
  rw [add_sub_add_left_eq_sub,H₁] at H₂
  have H := mul_left_cancel₀ (a := 2*(Real.pi:ℂ)*Complex.I) (by exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) H₂
  exact_mod_cast H.symm

theorem winding_normalized {F : ℂ → ℂ} (hF : IsHomeomorph F) (c : ℂ) {r R : ℝ} (hr : 0 < r) (hR : 0 < R)
    (hw : windingNumber (diskBoundaryCurve F hF.continuous c (r*R)) (F c) = 1) :
    windingNumber (diskBoundaryCurve (normalizedCornerMap F c r) (normalizedCornerMap_continuous hF.continuous c r) 0 R) 0 = 1 := by
  let N := coordinateAmplitude F c r
  let γ := diskBoundaryCurve F hF.continuous c (r*R)
  let δ := diskBoundaryCurve (normalizedCornerMap F c r) (normalizedCornerMap_continuous hF.continuous c r) 0 R
  have hp : 0 < N := coordinateAmplitude_pos hF.continuous hF.bijective.1 c hr
  have hγ : γ 0 = γ 1 := by
    change F (circleMap c _ (2*Real.pi*(0:ℝ)-Real.pi)) = F (circleMap c _ (2*Real.pi*(1:ℝ)-Real.pi))
    congr 1
    have hh := (periodic_circleMap c (r*R)) (-Real.pi)
    rw [show -Real.pi+2*Real.pi = Real.pi by ring] at hh
    simpa only [mul_zero,zero_sub,mul_one,show 2*Real.pi-Real.pi=Real.pi by ring] using hh.symm
  have hne (s : unitInterval) : γ s ≠ F c := by
    apply hF.bijective.1.ne
    have h := circleMap_mem_sphere' c (r*R) (2*Real.pi*(s:ℝ)-Real.pi)
    rw [abs_of_pos (mul_pos hr hR)] at h
    exact fun hz => (mul_pos hr hR).ne (by simpa only [hz,mem_sphere,dist_self] using h)
  apply (winding_scale_increment (γ := γ) (δ := δ) (q := F c) (b := ((N⁻¹:ℝ):ℂ))
    (Complex.ofReal_ne_zero.mpr (inv_ne_zero hp.ne')) _ hγ hne).trans hw
  intro s
  change N⁻¹ • (F (zoom c r (circleMap 0 R _))-F c) = ((N⁻¹:ℝ):ℂ)*(F (circleMap c (r*R) _)-F c)
  simp [zoom,circleMap,Complex.real_smul,mul_assoc]

end Muskat.Two
