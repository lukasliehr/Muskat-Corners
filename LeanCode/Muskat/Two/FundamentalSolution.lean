module

public import Muskat.Two.EqualStream
public import Muskat.Two.VelocityEquation

@[expose] public section

/-! The fundamental solution for the stream's horizontal source. The angular
derivative integrates to zero by periodicity; the radial derivative gives the
first derivative of the test at the pole. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof Complex
open scoped Topology ContDiff Laplacian

namespace Muskat.Two

theorem directional_components (A : ℂ →L[ℝ] ℝ) (v : ℂ) :
    A v = v.re * A 1 + v.im * A I := by
  have he : v.re • (1 : ℂ) + v.im • I = v := by simp [real_smul]
  calc
    _ = A (v.re • 1 + v.im • I) := congrArg _ he.symm
    _ = _ := by simp only [map_add,map_smul,smul_eq_mul]

/-- Distributionally, Δ Re(1/z) is 2π times the horizontal derivative of
the point mass. This is the kernel equation for the equal-viscosity stream. -/
theorem logKernel_weakLaplacian {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) :
    (∫ z, logKernel z * (Δ φ) z) = -(2*Real.pi) * spatialD 1 φ 0 := by
  let X := spatialD 1 φ
  let Y := spatialD I φ
  have hX := spatialD_test hφ 1
  have hY := spatialD_test hφ I
  let e (θ : ℝ) := circleMap 0 1 θ
  let Z (v : ℝ × ℝ) := circleMap 0 v.1 v.2
  have hZ : Continuous Z := by dsimp [Z,circleMap]; fun_prop
  have he : Continuous e := (differentiable_circleMap 0 1).continuous
  have hzm (v : ℝ × ℝ) : Z v = v.1 • e v.2 := by simp [Z,e,circleMap,real_smul]
  have hpolar (v : ℝ × ℝ) : Complex.polarCoord.symm v = Z v := by
    simp [Z,circleMap, Complex.exp_mul_I]
  have hnorm (v : ℝ × ℝ) : ‖Z v‖ = |v.1| := norm_circleMap_zero ..
  let F (v : ℝ × ℝ) := fderiv ℝ X (Z v) (e v.2)
  let G (v : ℝ × ℝ) := fderiv ℝ Y (Z v) (e v.2*I)
  have hcF : Continuous F := ((hX.1.continuous_fderiv (by simp)).comp hZ).clm_apply (he.comp continuous_snd)
  have hcG : Continuous G := ((hY.1.continuous_fderiv (by simp)).comp hZ).clm_apply
    ((he.comp continuous_snd).mul continuous_const)
  have hid (v : ℝ × ℝ) (hr : 0 < v.1) :
      v.1 • (logKernel (Z v) * (Δ φ) (Z v)) = F v + G v := by
    have hlog : logKernel (Z v) = (e v.2).re/v.1 := by
      rw [hzm]
      simp [logKernel,real_smul,mul_inv_rev,← ofReal_inv,inv_re,← Complex.sq_norm,
        e,norm_circleMap_zero, div_eq_mul_inv]
    have hm := congrFun (mixedPartials hφ I 1) (Z v)
    change fderiv ℝ X (Z v) I = fderiv ℝ Y (Z v) 1 at hm
    rw [hlog,laplacian_eq_spatialD ((hφ.1.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt)]
    change v.1 * ((e v.2).re / v.1 * ((fderiv ℝ X (Z v)) 1 + (fderiv ℝ Y (Z v)) I)) =
      fderiv ℝ X (Z v) (e v.2) + fderiv ℝ Y (Z v) (e v.2*I)
    rw [directional_components _ (e v.2), directional_components _ (e v.2*I),hm]
    simp only [Complex.mul_re,Complex.mul_im,I_re,I_im,mul_zero,zero_sub,mul_one,add_zero]
    field_simp [hr.ne']
    ring
  obtain ⟨R,hR,hbound⟩ := hφ.2.1.isBounded.exists_pos_norm_lt
  let J := Ioc (0 : ℝ) R
  let T := Ioo (-Real.pi) Real.pi
  let V := J ×ˢ T
  have hV : MeasurableSet V := measurableSet_Ioc.prod measurableSet_Ioo
  have hbound' (v : ℝ × ℝ) (hv : R ≤ v.1) : Z v ∉ tsupport φ := by
    intro hz
    have hh := hbound (Z v) hz
    rw [hnorm,abs_of_pos (hR.trans_le hv)] at hh
    exact hv.not_gt hh
  have hzz (v : ℝ × ℝ) (hv : R ≤ v.1) : X (Z v) = 0 ∧ F v = 0 ∧ G v = 0 := by
    have hn := hbound' v hv
    have hx : Z v ∉ tsupport X := fun hh => hn (spatialD_tsupport_subset 1 φ hh)
    have hy : Z v ∉ tsupport Y := fun hh => hn (spatialD_tsupport_subset I φ hh)
    exact ⟨image_eq_zero_of_notMem_tsupport hx,by simp [F,fderiv_of_notMem_tsupport ℝ hx],
      by simp [G,fderiv_of_notMem_tsupport ℝ hy]⟩
  have hsub : V ⊆ (Ioi 0 ×ˢ T) := Set.prod_mono_left fun _ hx => hx.1
  have hcut : (∫ v in Ioi 0 ×ˢ T, F v + G v) = ∫ v in V, F v + G v := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) hsub
    rintro v ⟨hv,hn⟩
    have hh : R < v.1 := lt_of_not_ge (fun hh => hn ⟨⟨hv.1,hh⟩,hv.2⟩)
    rw [(hzz v hh.le).2.1,(hzz v hh.le).2.2,add_zero]
  let box := Icc (0:ℝ) R ×ˢ Icc (-Real.pi) Real.pi
  have hb : IsCompact box := isCompact_Icc.prod isCompact_Icc
  have hvb : V ⊆ box := Set.prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self
  have hiF : IntegrableOn F V :=  (hcF.continuousOn.integrableOn_compact hb).mono_set hvb
  have hiG : IntegrableOn G V :=  (hcG.continuousOn.integrableOn_compact hb).mono_set hvb
  have hprod : volume.restrict V = (volume.restrict J).prod (volume.restrict T) := by
    rw [Measure.volume_eq_prod,Measure.prod_restrict]
  have hrad (θ : ℝ) : (∫ r in J, F (r,θ)) = -X 0 := by
    rw [show J = Ioc 0 R from rfl,← intervalIntegral.integral_of_le hR.le]
    have hd (u : ℝ) : HasDerivAt (fun r : ℝ => X (Z (r,θ))) (F (u,θ)) u := by
      have hh : HasDerivAt (fun v : ℝ => Z (v,θ)) (e θ) u := by
        simpa [hzm] using (hasDerivAt_id u).smul_const (e θ)
      exact (hX.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hh
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((hcF.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ..),
      (hzz (R,θ) le_rfl).1]
    simp [Z,circleMap]
  have hang (u : ℝ) (hu : 0 < u) : (∫ θ in T, G (u,θ)) = 0 := by
    have hd (θ : ℝ) : HasDerivAt (fun v => Y (Z (u,v))) (u*G (u,θ)) θ := by
      have hh := (hY.1.differentiable (by simp) (Z (u,θ))).hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_circleMap 0 u θ)
      apply hh.congr_deriv
      change fderiv ℝ Y (Z (u,θ)) (Z (u,θ)*I) = _
      rw [hzm,smul_mul_assoc,map_smul]
      simp only [G,hzm,smul_eq_mul]
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (a := -Real.pi) (b := Real.pi) (fun θ _ => hd θ)
      ((continuous_const.mul (hcG.comp (continuous_const.prodMk continuous_id))).intervalIntegrable ..)
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_of_le (by linarith [Real.pi_pos])] at hI
    have hsame : Z (u,Real.pi) = Z (u,-Real.pi) := by simp [Z,circleMap,Complex.exp_mul_I]
    rw [hsame,sub_self] at hI
    rw [show T = Ioo (-Real.pi) Real.pi from rfl,← integral_Ioc_eq_integral_Ioo]
    exact (mul_eq_zero.mp hI).resolve_left hu.ne'
  let integrand : ℂ → ℝ := fun z => logKernel z * (Δ φ) z
  change (∫ z, integrand z) = _
  rw [← Complex.integral_comp_polarCoord_symm integrand]
  simp only [integrand,hpolar]
  calc
    _ = ∫ v in Ioi 0 ×ˢ T, F v + G v :=
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun v hv => hid v hv.1
    _ = _ := hcut
    _ = _ := by
      rw [integral_add hiF hiG,hprod,integral_prod_symm F (hprod ▸ hiF),integral_prod G (hprod ▸ hiG)]
      simp_rw [hrad]
      rw [setIntegral_eq_zero_of_forall_eq_zero (fun u hu => hang u hu.1),add_zero,setIntegral_const]
      simp [T,measureReal_def,Real.volume_Ioo,Real.pi_pos.le,smul_eq_mul,X,two_mul]
      ring

end Muskat.Two
