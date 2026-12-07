import Muskat.Two.Wedge

/-! Explicit angular integration of the inverse-square kernel on wedges. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof Complex
open scoped Topology ContDiff

namespace Muskat.Two

private def slopeSector (m : ℝ) : Set ℂ := {z | 0 < z.re ∧ z.im < m*z.re}

private theorem measurable_slopeSector (m : ℝ) : MeasurableSet (slopeSector m) :=
  ((isOpen_lt continuous_const Complex.continuous_re).inter
    (isOpen_lt Complex.continuous_im (continuous_const.mul Complex.continuous_re))).measurableSet

private theorem angular_sector {θ : ℝ} (hθ : θ ∈ Ioo (-Real.pi) Real.pi) (m : ℝ) :
    (0 < Real.cos θ ∧ Real.sin θ < m*Real.cos θ) ↔ θ ∈ Ioo (-(Real.pi/2)) (Real.arctan m) := by
  have hc : 0 < Real.cos θ ↔ θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := by
    refine ⟨?_,Real.cos_pos_of_mem_Ioo⟩
    intro h
    constructor
    · by_contra! hn
      have hh := Real.cos_nonpos_of_pi_div_two_le_of_le (x := -θ) (by linarith) (by linarith [hθ.1,Real.pi_pos])
      rw [Real.cos_neg] at hh
      exact h.not_ge hh
    · by_contra! hn
      exact h.not_ge (Real.cos_nonpos_of_pi_div_two_le_of_le hn (by linarith [hθ.2,Real.pi_pos]))
  have hcrit (h : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2)) :
      Real.sin θ < m*Real.cos θ ↔ θ < Real.arctan m := by
    rw [← div_lt_iff₀ (hc.mpr h),← Real.tan_eq_sin_div_cos]
    simpa only [Real.tan_arctan] using Real.strictMonoOn_tan.lt_iff_lt h (Real.arctan_mem_Ioo m)
  constructor
  · rintro ⟨h,h'⟩
    exact ⟨(hc.mp h).1,(hcrit (hc.mp h)).mp h'⟩
  · intro h
    have hh : θ ∈ Ioo (-(Real.pi/2)) (Real.pi/2) := ⟨h.1,h.2.trans (Real.arctan_lt_pi_div_two _)⟩
    exact ⟨hc.mpr hh,(hcrit hh).mpr h.2⟩

private def angularKernel (θ : ℝ) : ℂ := ((circleMap 0 1 θ)^2)⁻¹

private theorem sector_integral (m : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (∫ ζ in slopeSector m, annularKernel r R ζ) =
      Real.log (R/r) • ∫ θ in -(Real.pi/2)..Real.arctan m, angularKernel θ := by
  let T := Ioo (-Real.pi) Real.pi
  let J := Ioo (-(Real.pi/2)) (Real.arctan m)
  let A (t : ℝ) := (Ioc r R).indicator (fun s => s⁻¹) t
  let B (θ : ℝ) := J.indicator angularKernel θ
  let f := (slopeSector m).indicator (annularKernel r R)
  have he (v : ℝ × ℝ) (hv : v ∈ Ioi 0 ×ˢ T) :
      v.1 • f (Complex.polarCoord.symm v) = A v.1 • B v.2 := by
    have hp : 0 < v.1 := hv.1
    let e := circleMap 0 1 v.2
    have hz : Complex.polarCoord.symm v = v.1 • e := by simp [e,circleMap,Complex.exp_mul_I,real_smul,mul_add]
    have hn : ‖Complex.polarCoord.symm v‖ = v.1 := by rw [norm_polarCoord_symm,abs_of_pos hp]
    have hsec : Complex.polarCoord.symm v ∈ slopeSector m ↔ v.2 ∈ J := by
      change (0 < (Complex.polarCoord.symm v).re ∧
        (Complex.polarCoord.symm v).im < m*(Complex.polarCoord.symm v).re) ↔ _
      rw [hz]
      simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
        zero_mul,sub_zero,add_zero,e,circleMap_zero_im,circleMap_zero_re,one_mul,mul_pos_iff_of_pos_left hp,
        show m*(v.1*Real.cos v.2) = v.1*(m*Real.cos v.2) by ring,mul_lt_mul_iff_right₀ hp]
      exact angular_sector hv.2 m
    by_cases h : v.2 ∈ J
    · rw [show f (Complex.polarCoord.symm v) = annularKernel r R (Complex.polarCoord.symm v) from
        indicator_of_mem (hsec.mpr h) _,show B v.2 = angularKernel v.2 from indicator_of_mem h _,annularKernel,hn]
      by_cases h' : v.1 ∈ Ioc r R
      · rw [if_pos h',show A v.1 = v.1⁻¹ from indicator_of_mem h' _,hz]
        change (v.1 : ℝ) • ((v.1 • e)^2)⁻¹ = v.1⁻¹ • (e^2)⁻¹
        have hvc : (v.1 : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
        simp only [Complex.real_smul,mul_pow,Complex.ofReal_inv]
        have hen : e ≠ 0 := by simp [e,circleMap]
        field_simp [hvc,hen]
      · simp only [h',if_false,A,indicator_of_notMem h',smul_zero,zero_smul]
    · simp only [f,B,indicator_of_notMem (hsec.not.mpr h),indicator_of_notMem h,smul_zero]
  rw [← integral_indicator (measurable_slopeSector m)]
  change (∫ ζ, f ζ) = _
  rw [← Complex.integral_comp_polarCoord_symm f]
  change (∫ v in Ioi 0 ×ˢ T, v.1 • f (Complex.polarCoord.symm v)) = _
  rw [setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) he,Measure.volume_eq_prod,
    ← Measure.prod_restrict,integral_prod_smul A B]
  have hA : (∫ v in Ioi 0, A v) = Real.log (R/r) := by
    rw [show A = (Ioc r R).indicator (fun s => s⁻¹) from rfl,integral_indicator measurableSet_Ioc,
      Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr (show Ioc r R ⊆ Ioi 0 from fun _ hh => hr.trans hh.1),
      ← intervalIntegral.integral_of_le hR,integral_inv_of_pos hr (hr.trans_le hR)]
  have hJT : J ⊆ T := fun θ h => ⟨by linarith [h.1,Real.pi_pos],by linarith [h.2,Real.arctan_lt_pi_div_two m,Real.pi_pos]⟩
  rw [hA,show B = J.indicator angularKernel from rfl,integral_indicator measurableSet_Ioo,
    Measure.restrict_restrict measurableSet_Ioo,inter_eq_left.mpr hJT,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (Real.neg_pi_div_two_lt_arctan m).le]

private theorem tiltedHalf_zero (m : ℝ) {r R : ℝ} (hr : 0 < r) :
    ∫ ζ in below (fun x => m*x), annularKernel r R ζ = 0 := by
  let D := below fun x => m*x
  let K := annularKernel r R
  have hm : MeasurableSet D := (isOpen_below (continuous_const.mul continuous_id)).measurableSet
  have hn : ∀ᵐ ζ : ℂ, ζ.im ≠ m*ζ.re := by
    simpa [ae_iff] using volume_graph_zero (g := fun x => m*x) (measurable_const.mul measurable_id)
  have he : (fun ζ : ℂ => D.indicator K (-ζ)) =ᵐ[volume] Dᶜ.indicator K := by
    filter_upwards [hn] with ζ hz
    rcases lt_or_gt_of_ne hz with h | h <;> simp [D,K,below,Set.indicator,annularKernel,h,h.not_gt]
  have hh : (∫ ζ in Dᶜ, K ζ) = ∫ ζ in D, K ζ := by
    rw [← integral_indicator hm.compl,← integral_congr_ae he,integral_neg_eq_self,integral_indicator hm]
  have ha := integral_add_compl hm (integrable_annularKernel (R := R) hr)
  change (∫ ζ in D, K ζ) + (∫ ζ in Dᶜ, K ζ) = ∫ ζ, K ζ at ha
  rw [hh,show (∫ ζ, K ζ) = 0 from annularKernel_integral_zero r R] at ha
  linear_combination (1/2:ℂ)*ha

theorem wedge_annular_moment (p q : ℝ) {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) :
    (∫ ζ, (stripSource (wedge p q) ζ : ℂ)*annularKernel r R ζ) =
      Real.log (R/r) • ∫ θ in Real.arctan p..Real.arctan q, angularKernel θ := by
  let K := annularKernel r R
  let D := below fun x => p*x
  let D₀ := below fun _ => 0
  have hK : Integrable K := integrable_annularKernel hr
  have hD : MeasurableSet D := (isOpen_below (continuous_const.mul continuous_id)).measurableSet
  have hD₀ : MeasurableSet D₀ := (isOpen_below continuous_const).measurableSet
  have he (ζ : ℂ) : (stripSource (wedge p q) ζ : ℂ)*K ζ =
      (slopeSector q).indicator K ζ - (slopeSector p).indicator K ζ + (D.indicator K ζ-D₀.indicator K ζ) := by
    rcases lt_trichotomy ζ.re 0 with h | h | h
    · by_cases hp : ζ.im < p*ζ.re <;> by_cases hz : ζ.im < 0 <;>
        simp [stripSource,slopeSector,Set.indicator,below,wedge,D,D₀,h,h.not_gt,hp,hz]
    · by_cases hz : ζ.im < 0 <;> simp [stripSource,slopeSector,Set.indicator,below,wedge,D,D₀,h,hz]
    · by_cases hp : ζ.im < p*ζ.re <;> by_cases hq : ζ.im < q*ζ.re <;> by_cases hz : ζ.im < 0 <;>
        simp [stripSource,slopeSector,Set.indicator,below,wedge,D,D₀,h,h.not_gt,hp,hq,hz]
  change (∫ ζ, (stripSource (wedge p q) ζ : ℂ)*K ζ) = _
  simp_rw [he]
  have hq := hK.indicator (measurable_slopeSector q)
  have hp := hK.indicator (measurable_slopeSector p)
  have hadd := integral_add (hq.sub hp) ((hK.indicator hD).sub (hK.indicator hD₀))
  simp only [Pi.sub_apply] at hadd
  rw [hadd,integral_sub hq hp,
    integral_sub (hK.indicator hD) (hK.indicator hD₀),integral_indicator (measurable_slopeSector q),
    integral_indicator (measurable_slopeSector p),integral_indicator hD,integral_indicator hD₀,
    show (∫ ζ in D, K ζ) = 0 from tiltedHalf_zero p hr,
    show (∫ ζ in D₀, K ζ) = 0 from annularKernel_flatIntegral hr,sub_zero,add_zero,
    show (∫ ζ in slopeSector q, K ζ) = _ from sector_integral q hr hR,
    show (∫ ζ in slopeSector p, K ζ) = _ from sector_integral p hr hR,← smul_sub]
  congr 1
  have hC : Continuous angularKernel := ((differentiable_circleMap 0 1).continuous.pow 2).inv₀ (by simp [circleMap])
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable ..) (hC.intervalIntegrable ..)).symm

private theorem angularKernel_continuous : Continuous angularKernel :=
  ((differentiable_circleMap 0 1).continuous.pow 2).inv₀ (by simp [circleMap])

private theorem angularKernel_physical (q θ : ℝ) :
    ((⟨1,q⟩ : ℂ)*angularKernel θ).re = Real.cos (2*θ) + q*Real.sin (2*θ) := by
  let e := circleMap 0 1 θ
  have he : ‖e‖ = 1 := by simp [e,norm_circleMap_zero]
  have hE : angularKernel θ = (star e)^2 := by
    change (e^2)⁻¹ = _
    rw [← inv_pow,Complex.inv_eq_conj he]
    rfl
  rw [hE,Real.cos_two_mul,Real.sin_two_mul]
  simp only [pow_two,Complex.mul_re,Complex.mul_im,Complex.star_def,Complex.conj_re,Complex.conj_im,
    e,circleMap_zero_im,circleMap_zero_re,one_mul]
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem wedge_angular_coefficient (p q : ℝ) :
    ((⟨1,q⟩ : ℂ)*(∫ θ in Real.arctan p..Real.arctan q, angularKernel θ)).re = (q-p)/(1+p^2) := by
  let Z : ℂ := ⟨1,q⟩
  let P (u : ℝ) := (Real.sin (2*u)-q*Real.cos (2*u))/2
  have hD (u : ℝ) : HasDerivAt P (Real.cos (2*u)+q*Real.sin (2*u)) u := by
    have hh := (hasDerivAt_id u).const_mul 2
    apply ((hh.sin.sub (hh.cos.const_mul q)).div_const 2).congr_deriv
    simp [id]; ring
  have hprim (u : ℝ) : P (Real.arctan u) = (2*u-q*(1-u^2))/(2*(1+u^2)) := by
    have hh : Real.sin (Real.arctan u) = u*Real.cos (Real.arctan u) := by
      exact (div_eq_iff (Real.cos_arctan_pos u).ne').mp (by rw [← Real.tan_eq_sin_div_cos,Real.tan_arctan])
    have hc := Real.cos_sq_arctan u
    dsimp only [P]
    rw [Real.sin_two_mul,Real.cos_two_mul,hh]
    have hden : 0 < 1+u^2 := by positivity
    field_simp [hden.ne'] at hc ⊢
    nlinarith [congrArg (fun x : ℝ => 2*u*x) hc,congrArg (fun x : ℝ => 2*q*x) hc]
  have hq : P (Real.arctan q) = q/2 := by rw [hprim]; field_simp; ring
  have he : (Z*(∫ θ in Real.arctan p..Real.arctan q, angularKernel θ)).re =
      ∫ θ in Real.arctan p..Real.arctan q, (Z*angularKernel θ).re := by
    rw [← intervalIntegral.integral_const_mul]
    exact (Complex.reCLM.intervalIntegral_comp_comm
      ((continuous_const.mul angularKernel_continuous).intervalIntegrable ..)).symm
  change (Z*(∫ θ in Real.arctan p..Real.arctan q, angularKernel θ)).re = _
  rw [he]
  simp only [Z,angularKernel_physical]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hD θ)
    ((by fun_prop : Continuous (fun θ => Real.cos (2*θ)+q*Real.sin (2*θ))).intervalIntegrable ..),hq,hprim]
  field_simp
  ring

/-- The non-affine right flank of an exact wedge has nonzero logarithmic
coefficient whenever p and q differ. This is the scale identity used by the
corner bending test on the interval (1,2). -/
theorem wedge_right_trace (p q c X : ℝ) (hX : 1 ≤ X) :
    renormalizedStream c (wedge p q) ⟨X,wedge p q X⟩ =
      X*renormalizedStream c (wedge p q) ⟨1,q⟩ -
        c*((q-p)/(1+p^2))*X*Real.log X := by
  let Z : ℂ := ⟨1,q⟩
  have hp := zero_lt_one.trans_le hX
  have hz : (⟨X,wedge p q X⟩ : ℂ) = X • Z := by
    apply Complex.ext <;> simp [Z,Complex.real_smul,wedge,hp.not_gt,mul_comm]
  rw [hz,wedgeStream_scale hX p q c]
  let K := annularKernel X⁻¹ 1
  let d := stripSource (wedge p q)
  have hk : Integrable K := integrable_annularKernel (inv_pos.mpr hp)
  have hI : Integrable (fun ζ : ℂ => (d ζ : ℂ)*K ζ) := by
    apply hk.norm.mono'
      ((Complex.measurable_ofReal.comp (measurable_stripSource (wedge_continuous p q))).aestronglyMeasurable.mul
        hk.aestronglyMeasurable)
    filter_upwards with ζ
    change ‖(d ζ:ℂ)*K ζ‖ ≤ _
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_stripSource_le _ _)
  have he : (∫ ζ, d ζ*(Z*K ζ).re) = (Z*(∫ ζ, (d ζ:ℂ)*K ζ)).re := by
    rw [← integral_const_mul]
    have hh := Complex.reCLM.integral_comp_comm (hI.const_mul Z)
    simp only [Complex.reCLM_apply] at hh
    rw [← hh]
    congr 1
    funext ζ
    rw [mul_left_comm,Complex.re_ofReal_mul]
  have hA := wedge_annular_moment p q (inv_pos.mpr hp) (inv_le_one_of_one_le₀ hX)
  change (∫ ζ, (d ζ:ℂ)*K ζ) = _ at hA
  change X*renormalizedStream c (wedge p q) Z-c*X*(∫ ζ, d ζ*(Z*K ζ).re) = _
  rw [he,hA]
  simp only [one_div,inv_inv,Complex.real_smul]
  rw [mul_left_comm Z (↑(Real.log X)),Complex.re_ofReal_mul]
  change _ - c*X*(Real.log X*((⟨1,q⟩:ℂ)*(∫ θ in Real.arctan p..Real.arctan q, angularKernel θ)).re) = _
  rw [wedge_angular_coefficient]
  ring

end Muskat.Two
