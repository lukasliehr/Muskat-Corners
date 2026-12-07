module

public import Muskat.Analysis.DiskStokes

@[expose] public section

/-! # The radial winding identity for smooth maps of the plane -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric Real unitInterval
open scoped Topology ContDiff
namespace Muskat.Proof

theorem radial_test_mass {h : ℝ → ℝ} (hc : Continuous h) {ρ : ℝ} (hρ : 0 < ρ)
    (hoff : ∀ t ≥ ρ^2, h t=0) :
    (∫ z : ℂ, h (‖z‖^2)) = π*(∫ t in (0:ℝ)..ρ^2,h t) := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := closedBall (0:ℂ) ρ) (fun z hz =>
    hoff _ ((sq_le_sq₀ hρ.le (norm_nonneg _)).mpr (lt_of_not_ge (mt mem_closedBall_zero_iff.mpr hz)).le))]
  rw [integral_closedDisk_polar (f := fun z : ℂ => h (‖z‖^2)) 0 hρ.le (hc.comp (continuous_norm.pow 2))]
  simp only [norm_circleMap_zero,sq_abs,intervalIntegral.integral_const,smul_eq_mul]
  let F (r : ℝ) := π*(∫ t in 0..r^2, h t)
  have he (r : ℝ) : HasDerivAt F ((π- -π)*(r*h (r^2))) r := by
    have H := (((hc.integral_hasStrictDerivAt 0 (r^2)).hasDerivAt.comp r (hasDerivAt_pow 2 r)).const_mul π)
    refine H.congr_deriv ?_; norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => he r)
    (((continuous_const.mul (continuous_id.mul (hc.comp (continuous_id.pow 2)))).intervalIntegrable _ _))]
  simp [F]

theorem smooth_radial_degree {u v : ℂ → ℝ} (cu : ContDiff ℝ 2 u) (cv : ContDiff ℝ 2 v) :
    let F (z : ℂ) := (⟨u z,v z⟩ : ℂ)
    RadialDegreeLaw F (Complex.equivRealProdCLM.symm.continuous.comp (cu.continuous.prodMk cv.continuous)) (mapJacobian u v) := by
  intro F c R hR q ρ hρ h ch hp hoff hbound
  let f (z : ℂ) := u z-q.re
  let g (z : ℂ) := v z-q.im
  have cf : ContDiff ℝ 2 f := cu.sub contDiff_const
  have cg : ContDiff ℝ 2 g := cv.sub contDiff_const
  let A := radialPrimitive h
  have hA := radialPrimitive_smooth ch hp
  have st := disk_angular_stokes cf cg (hA.of_le (by decide)) ch.continuous (radialPrimitive_identity ch.continuous)
    c hR.le
  let H := F ∘ (fun t : ℝ => circleMap c R (2*π*t-π))
  let p := fun t : ℝ => diskParam c (⟨R,t⟩:ℂ)
  have pd (t : ℝ) : p t = circleMap c R (2*π*t-π) := diskParam_eq c R t
  have cs : ContDiff ℝ 2 H := by
    have cF : ContDiff ℝ 2 F := Complex.equivRealProdCLM.symm.contDiff.comp (cu.prodMk cv)
    have hline : ContDiff ℝ 2 (fun t : ℝ => (⟨R,t⟩:ℂ)) := Complex.equivRealProdCLM.symm.contDiff.comp (contDiff_const.prodMk contDiff_id)
    exact cF.comp (by simpa only [← funext pd,p,Function.comp_def] using ((diskParam_smooth c).of_le (by decide : (2:ℕ∞ω)≤∞)).comp hline)
  have chord (z : ℂ) : ‖F z-q‖^2=f z^2+g z^2 := by rw [Complex.sq_norm,Complex.normSq_apply]; simp [F,f,g,sq]
  have jac (z : ℂ) : mapJacobian f g z = mapJacobian u v z := by simp [mapJacobian,spatialD,f,g,fderiv_sub_const]
  let m := (∫ t in (0:ℝ)..ρ^2,h t)/2
  have hne (t : ℝ) : H t ≠ q := sub_ne_zero.mp (norm_pos_iff.mp (hρ.trans (hbound _ (circleMap_mem_sphere c hR.le _))))
  have hangular (t : ℝ) : angularForm A (f ∘ diskParam c) (g ∘ diskParam c) Complex.I ⟨R,t⟩ =
      m * (deriv H t/(H t-q)).im := by
    let x := p t
    let z := H t-q
    have hz : z ≠ 0 := sub_ne_zero.mpr (hne t)
    have hx : H t = F x := by rw [show x = circleMap c R (2*π*t-π) from pd t]; rfl
    have hs : ρ^2 ≤ ‖z‖^2 := (sq_le_sq₀ hρ.le (norm_nonneg _)).mpr (hbound _ (circleMap_mem_sphere c hR.le _)).le
    have hq : (f ∘ diskParam c) ⟨R,t⟩ ^2 + (g ∘ diskParam c) ⟨R,t⟩ ^2 = ‖z‖^2 := by
      change f x^2+g x^2=‖H t-q‖^2
      rw [hx,chord]
    let line (s : ℝ) : ℂ := ⟨R,s⟩
    have dl : HasDerivAt line Complex.I t := by
      rw [show line = fun s : ℝ => (R:ℂ)+(s:ℂ)*Complex.I by funext s; apply Complex.ext <;> simp [line]]
      simpa using ((Complex.ofRealCLM.hasFDerivAt (x := t)).hasDerivAt.mul_const Complex.I).const_add (R:ℂ)
    have dx (a : ℂ → ℝ) (ca : ContDiff ℝ 2 a) : deriv (a ∘ p) t = spatialD Complex.I (a ∘ diskParam c) ⟨R,t⟩ :=
      (((ca.comp ((diskParam_smooth c).of_le (by decide))).differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt t dl).deriv
    have fr : f ∘ p = fun s => (H s).re-q.re := by funext s; change u (p s)-_ = _; rw [pd]; rfl
    have gr : g ∘ p = fun s => (H s).im-q.im := by funext s; change v (p s)-_ = _; rw [pd]; rfl
    have H' := (cs.differentiable (by decide) t).hasDerivAt
    have dfr := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t H').sub_const q.re
    have dgr := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t H').sub_const q.im
    rw [angularForm,hq,show A (‖z‖^2) = m/‖z‖^2 from radialPrimitive_outside ch.continuous hρ hoff hs,
      ← dx g cg,← dx f cf,fr,gr]
    have df' : deriv (fun s => (H s).re-q.re) t = (deriv H t).re := dfr.deriv
    have dg' : deriv (fun s => (H s).im-q.im) t = (deriv H t).im := dgr.deriv
    rw [df',dg',Complex.div_im,← Complex.sq_norm]
    change m/‖z‖^2*(f x*(deriv H t).im-g x*(deriv H t).re) = m*((deriv H t).im*z.re/‖z‖^2-(deriv H t).re*z.im/‖z‖^2)
    have fr' : f x=z.re := by dsimp [z]; rw [hx]
    have gr' : g x=z.im := by dsimp [z]; rw [hx]
    rw [fr',gr']; ring
  have periodic : H 0 = H 1 := by
    apply congrArg F
    simp [circleMap,Complex.exp_mul_I,show 2*π-π = π by ring]
  have Hwind := angular_integral_winding (cs.of_le (by decide)) periodic q (fun t _ => hne t)
  have hs' : (∫ z in closedBall c R, h (‖F z-q‖^2)*mapJacobian u v z) =
      ∫ t in (0:ℝ)..1, m*(deriv H t/(H t-q)).im := by
    simp_rw [chord]
    change (∫ z in closedBall c R, h (f z^2+g z^2)*mapJacobian f g z) =
      ∫ t in (0:ℝ)..1,angularForm A (f ∘ diskParam c) (g ∘ diskParam c) Complex.I ⟨R,t⟩ at st
    simp_rw [hangular,jac] at st
    exact st
  rw [hs',intervalIntegral.integral_const_mul,Hwind,radial_test_mass ch.continuous hρ hoff]
  change m*(2*π*(windingNumber (unitCurve H _) q:ℝ)) =
    (windingNumber (unitCurve H _) q:ℝ) * (π*(∫ t in (0:ℝ)..ρ^2, h t))
  dsimp only [m]; ring

end Muskat.Proof
