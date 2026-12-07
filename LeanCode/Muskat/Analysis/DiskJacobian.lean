module

public import Muskat.Analysis.DiskPolar
public import Muskat.Analysis.JacobianForm
public import Muskat.Analysis.PlanarFlux
public import Muskat.Analysis.RadialDegree

@[expose] public section

/-! # Pullback of a radial Jacobian test to the normalized polar rectangle -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric Real unitInterval
open scoped Topology ContDiff
namespace Muskat.Proof

def unitDirection (t : ℝ) : ℂ := circleMap 0 1 (2*π*t-π)
def diskParam (c z : ℂ) : ℂ := c + z.re • unitDirection z.im
theorem unitDirection_smooth : ContDiff ℝ ∞ unitDirection := by
  have H : ContDiff ℝ ∞ (fun t : ℝ => 2*π*t-π) := by fun_prop
  unfold unitDirection circleMap
  simp only [Complex.ofReal_one,one_mul,zero_add]
  exact ((Complex.ofRealCLM.contDiff.comp H).mul (contDiff_const (c := Complex.I))).cexp

theorem unitDirection_deriv (t : ℝ) : HasDerivAt unitDirection ((2*π) • (unitDirection t*Complex.I)) t := by
  let a := fun x : ℝ => 2*π*x-π
  have H := (hasDerivAt_circleMap 0 1 (a t)).scomp t (((hasDerivAt_id t).const_mul (2*π)).sub_const π)
  unfold unitDirection
  simpa only [a,Function.comp_def,id_eq,mul_one,Complex.ofReal_zero,sub_zero] using H

theorem diskParam_eq (c : ℂ) (r t : ℝ) : diskParam c ⟨r,t⟩ = circleMap c r (2*π*t-π) := by
  simp [diskParam,unitDirection,circleMap,Complex.real_smul]

theorem diskParam_smooth (c : ℂ) : ContDiff ℝ ∞ (diskParam c) :=
  contDiff_const.add (Complex.reCLM.contDiff.smul (unitDirection_smooth.comp Complex.imCLM.contDiff))

theorem diskParam_frame (c z : ℂ) :
    fderiv ℝ (diskParam c) z 1 = unitDirection z.im ∧
    fderiv ℝ (diskParam c) z Complex.I = (2*π*z.re) • (unitDirection z.im*Complex.I) := by
  have H := ((Complex.reCLM.hasFDerivAt (x := z)).smul
    ((unitDirection_deriv z.im).hasFDerivAt.comp z Complex.imCLM.hasFDerivAt)).const_add c
  have D : fderiv ℝ (diskParam c) z = _ := H.fderiv
  rw [D]
  constructor
  · change z.re • ((Complex.imCLM (1:ℂ)) • ((2*π) • (unitDirection z.im*Complex.I))) +
      Complex.reCLM (1:ℂ) • unitDirection z.im = _
    simp
  · change z.re • ((Complex.imCLM Complex.I) • ((2*π) • (unitDirection z.im*Complex.I))) +
      Complex.reCLM Complex.I • unitDirection z.im = _
    change z.re • ((1:ℝ) • ((2*π) • (unitDirection z.im*Complex.I))) + (0:ℝ) • unitDirection z.im =
      (2*π*z.re) • (unitDirection z.im*Complex.I)
    rw [one_smul,zero_smul,add_zero,smul_smul,mul_comm z.re]

theorem polar_Jacobian {f g : ℂ → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (c z : ℂ) :
    mapJacobian (f ∘ diskParam c) (g ∘ diskParam c) z = 2*π*z.re * mapJacobian f g (diskParam c z) := by
  let e := unitDirection z.im
  let D := fderiv ℝ f (diskParam c z)
  let G := fderiv ℝ g (diskParam c z)
  have he : e.re^2+e.im^2=1 := by
    have H : ‖e‖ = 1 := by simp [e,unitDirection,norm_circleMap_zero]
    nlinarith [Complex.sq_norm_sub_sq_re e,congrArg (·^2) H]
  have frame := diskParam_frame c z
  have hp := (diskParam_smooth c).differentiable (by simp) z
  unfold mapJacobian spatialD
  rw [fderiv_comp _ (hf _) hp,fderiv_comp _ (hg _) hp]
  simp only [ContinuousLinearMap.comp_apply,frame.1,frame.2,map_smul,smul_eq_mul]
  change D e*(2*π*z.re*G (e*Complex.I))-(2*π*z.re*D (e*Complex.I))*G e =
    2*π*z.re*(D 1*G Complex.I-D Complex.I*G 1)
  rw [clm_plane_coordinates D e,clm_plane_coordinates G e,clm_plane_coordinates D (e*Complex.I),
    clm_plane_coordinates G (e*Complex.I)]
  simp only [Complex.mul_I_re,Complex.mul_I_im,smul_eq_mul]
  linear_combination 2*π*z.re*(D 1*G Complex.I-D Complex.I*G 1)*he

theorem integral_closedDisk_param (c : ℂ) {R : ℝ} (hR : 0 ≤ R) {f : ℂ → ℝ} (hf : Continuous f) :
    (∫ z in closedBall c R, f z) = ∫ r in (0:ℝ)..R, ∫ t in (0:ℝ)..1, (2*π*r)*f (diskParam c ⟨r,t⟩) := by
  rw [integral_closedDisk_polar c hR hf]
  apply intervalIntegral.integral_congr
  intro r hr
  let H (t : ℝ) := r*f (circleMap c r t)
  have h := intervalIntegral.smul_integral_comp_add_mul (a := (0:ℝ)) (b := 1) H (2*π) (-π)
  simp only [mul_zero,add_zero,mul_one,show -π+2*π=π by ring,smul_eq_mul] at h
  change (∫ t in (-π)..π,H t) = _
  rw [← h,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  change 2*π*H (-π+2*π*t) = 2*π*r*f (diskParam c ⟨r,t⟩)
  rw [diskParam_eq]
  dsimp only [H]
  rw [show -π+2*π*t=2*π*t-π by ring]
  ring

/-- On the parameter rectangle, the integral of a curl is the sum of
the four oriented edge integrals. -/
theorem parameter_rectangle_green {p q : ℂ → ℝ} (hp : ContDiff ℝ 1 p) (hq : ContDiff ℝ 1 q) (R : ℝ) :
    (∫ r in (0:ℝ)..R, ∫ t in (0:ℝ)..1, spatialD 1 q ⟨r,t⟩-spatialD Complex.I p ⟨r,t⟩) =
      (∫ t in (0:ℝ)..1,q ⟨R,t⟩) - (∫ t in (0:ℝ)..1,q ⟨0,t⟩) -
      (∫ r in (0:ℝ)..R,p ⟨r,1⟩) + (∫ r in (0:ℝ)..R,p ⟨r,0⟩) := by
  let Q := Complex.equivRealProdCLM.symm
  let f := q ∘ Q
  let g := (-p) ∘ Q
  have cf : ContDiff ℝ 1 f := hq.comp Q.contDiff
  have cg : ContDiff ℝ 1 g := hp.neg.comp Q.contDiff
  let h (w : ℝ × ℝ) := (fderiv ℝ f w) (1,0) + fderiv ℝ g w (0,1)
  have hcont : Continuous h := ((cf.continuous_fderiv (by decide)).clm_apply continuous_const).add
    ((cg.continuous_fderiv (by decide)).clm_apply continuous_const)
  have H := integral2_divergence_prod_of_hasFDerivAt f g (fderiv ℝ f) (fderiv ℝ g) 0 0 R 1
    cf.continuous.continuousOn cg.continuous.continuousOn
    (fun z hz => (cf.differentiable (by decide) z).hasFDerivAt) (fun z hz => (cg.differentiable (by decide) z).hasFDerivAt)
    (hcont.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc))
  have he (r t : ℝ) : h (r,t) = spatialD 1 q ⟨r,t⟩-spatialD Complex.I p ⟨r,t⟩ := by
    have hn : DifferentiableAt ℝ (-p) (Q (r,t)) := hp.neg.differentiable (by decide) _
    dsimp only [h,f,g]
    rw [fderiv_comp _ (hq.differentiable (by decide) _) Q.differentiableAt,
      fderiv_comp _ hn Q.differentiableAt,fderiv_neg]
    rw [Q.fderiv]
    change spatialD 1 q ⟨r,t⟩ + -spatialD Complex.I p ⟨r,t⟩ = _
    abel
  change (∫ r in (0:ℝ)..R, ∫ t in (0:ℝ)..1,h (r,t)) = _ at H
  simp_rw [he] at H
  rw [H]
  change (((∫ r in (0:ℝ)..R,-p ⟨r,1⟩) - (∫ r in (0:ℝ)..R,-p ⟨r,0⟩)) + _) - _ = _
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_neg]
  change _+(∫ t in (0:ℝ)..1,q ⟨R,t⟩)-(∫ t in (0:ℝ)..1,q ⟨0,t⟩) = _
  ring

end Muskat.Proof
