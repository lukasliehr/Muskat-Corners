module

public import Muskat.Analysis.DiskJacobian

@[expose] public section

/-! # Stokes' formula for a radial test of a plane map -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric Real unitInterval
open scoped Topology ContDiff
namespace Muskat.Proof

theorem disk_angular_stokes {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {A : ℝ → ℝ} (hA : ContDiff ℝ 1 A) {h : ℝ → ℝ} (hc : Continuous h)
    (hrel : ∀ s, 2*(A s+s*deriv A s)=h s) (c : ℂ) {R : ℝ} (hR : 0 ≤ R) :
    let F := f ∘ diskParam c
    let G := g ∘ diskParam c
    (∫ z in closedBall c R, h (f z^2+g z^2)*mapJacobian f g z) =
      ∫ t in (0:ℝ)..1, angularForm A F G Complex.I ⟨R,t⟩ := by
  intro F G
  have H (w : ℂ → ℝ) (hw : ContDiff ℝ 2 w) (e : ℂ) : Continuous (spatialD e w) :=
    ((hw.fderiv_right (m := 1) (by decide)).clm_apply contDiff_const).continuous
  have cJ : Continuous (mapJacobian f g) := ((H f hf 1).mul (H g hg Complex.I)).sub ((H f hf Complex.I).mul (H g hg 1))
  have cint : Continuous (fun z => h (f z^2+g z^2)*mapJacobian f g z) :=
    (hc.comp ((hf.continuous.pow 2).add (hg.continuous.pow 2))).mul cJ
  rw [integral_closedDisk_param c hR cint]
  have cF : ContDiff ℝ 2 F := hf.comp ((diskParam_smooth c).of_le (by decide))
  have cG : ContDiff ℝ 2 G := hg.comp ((diskParam_smooth c).of_le (by decide))
  let p := angularForm A F G 1
  let q := angularForm A F G Complex.I
  have curl (r t : ℝ) : spatialD 1 q ⟨r,t⟩-spatialD Complex.I p ⟨r,t⟩ =
      (2*π*r)*(h (f (diskParam c ⟨r,t⟩)^2+g (diskParam c ⟨r,t⟩)^2)*mapJacobian f g (diskParam c ⟨r,t⟩)) := by
    rw [show spatialD 1 q ⟨r,t⟩-spatialD Complex.I p ⟨r,t⟩ = _ from
      angularForm_curl (hA.differentiable (by decide)) cF cG _,hrel]
    rw [show mapJacobian F G ⟨r,t⟩ = _ from polar_Jacobian (hf.differentiable (by decide)) (hg.differentiable (by decide)) c _]
    dsimp [F,G,Function.comp_def]; ring
  have gr := parameter_rectangle_green (angularForm_contDiff hA cF cG 1) (angularForm_contDiff hA cF cG Complex.I) R
  change (∫ r in (0:ℝ)..R,∫ t in (0:ℝ)..1,spatialD 1 q ⟨r,t⟩-spatialD Complex.I p ⟨r,t⟩) = _ at gr
  simp_rw [curl] at gr
  change (∫ r in (0:ℝ)..R,∫ t in (0:ℝ)..1,(2*π*r)*(h _*mapJacobian f g _)) = _
  rw [gr]
  have dir (w : ℂ → ℝ) (hw : ContDiff ℝ 2 w) (v z : ℂ) :
      spatialD v (w ∘ diskParam c) z = fderiv ℝ w (diskParam c z) (fderiv ℝ (diskParam c) z v) := by
    unfold spatialD; rw [fderiv_comp _ (hw.differentiable (by decide) _) ((diskParam_smooth c).differentiable (by simp) _)]
    rfl
  have hzero (t : ℝ) : q ⟨0,t⟩ = 0 := by
    simp [q,angularForm,F,G,dir _ hf,dir _ hg,(diskParam_frame c _).2]
  have ed : unitDirection 0 = unitDirection 1 := by
    simp [unitDirection,circleMap,Complex.exp_mul_I,Real.cos_neg,Real.sin_neg,show 2*π-π = π by ring]
  have htop (r : ℝ) : p ⟨r,0⟩=p ⟨r,1⟩ := by
    simp [p,angularForm,F,G,dir _ hf,dir _ hg,(diskParam_frame c _).1,diskParam,ed]
  change ((∫ t in (0:ℝ)..1,q ⟨R,t⟩) - (∫ t in (0:ℝ)..1,q ⟨0,t⟩) -
    (∫ r in (0:ℝ)..R,p ⟨r,1⟩) + (∫ r in (0:ℝ)..R,p ⟨r,0⟩)) = _
  simp_rw [hzero,htop]; simp [q]

theorem radialPrimitive_outside {h : ℝ → ℝ} (hc : Continuous h) {ρ : ℝ} (hρ : 0 < ρ)
    (hoff : ∀ t ≥ ρ^2, h t=0) {t : ℝ} (ht : ρ^2 ≤ t) :
    radialPrimitive h t = ((∫ s in (0:ℝ)..ρ^2,h s)/2)/t := by
  have h₀ : 0 < ρ^2 := sq_pos_of_pos hρ
  unfold radialPrimitive
  rw [if_neg (h₀.trans_le ht).ne',← intervalIntegral.integral_add_adjacent_intervals (b := ρ^2)
    (hc.intervalIntegrable ..) (hc.intervalIntegrable ..)]
  have he : (∫ s in ρ^2..t,h s) = ∫ _ in ρ^2..t,(0:ℝ) := intervalIntegral.integral_congr
    (fun s hs => hoff s ((uIcc_of_le ht ▸ hs : s ∈ Icc (ρ^2) t).1))
  rw [he]; simp; ring

end Muskat.Proof
