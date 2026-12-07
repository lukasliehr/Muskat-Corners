module

public import Muskat.Analysis.Winding

@[expose] public section

/-! # The angular integral of a smooth closed curve -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory unitInterval
open scoped Topology ContDiff
namespace Muskat.Proof

def unitCurve (f : ℝ → ℂ) (cf : Continuous f) : C(I,ℂ) := ⟨fun t => f t,cf.comp continuous_subtype_val⟩

/-- On an open segment a continuous logarithm lift of a differentiable
nonvanishing complex curve has derivative γ'/γ. -/
theorem log_lift_deriv {f l : ℝ → ℂ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (cl : ContinuousAt l t) (df : DifferentiableAt ℝ f t)
    (he : ∀ s ∈ Icc a b, Complex.exp (l s) = f s) :
    HasDerivAt l (deriv f t/f t) t := by
  have hn : f t ≠ 0 := (he t (Ioo_subset_Icc_self ht)) ▸ Complex.exp_ne_zero _
  let G (s : ℝ) := f s / f t
  have hG : G t = 1 := div_self hn
  have dG : HasDerivAt G (deriv f t/f t) t := df.hasDerivAt.div_const _
  have H := (dG.clog_real (hG ▸ Complex.one_mem_slitPlane)).const_add (l t)
  have heq : l =ᶠ[𝓝 t] (fun s => l t+log (G s)) := by
    have hc : ContinuousAt (fun s => (l s-l t).im) t := Complex.continuous_im.continuousAt.comp (cl.sub_const _)
    have hI : Ioo (-Real.pi) Real.pi ∈ 𝓝 ((l t-l t).im) := by
      simp only [sub_self,Complex.zero_im]; exact Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos
    filter_upwards [hc hI,isOpen_Ioo.mem_nhds ht] with s hI hs
    have hlg := Complex.log_exp (x := l s-l t) hI.1 hI.2.le
    rw [Complex.exp_sub,he s (Ioo_subset_Icc_self hs),he t (Ioo_subset_Icc_self ht)] at hlg
    change l s = l t+log (f s/f t)
    rw [hlg]; abel
  have hd : (deriv f t/f t)/G t = deriv f t/f t := by rw [hG,div_one]
  rw [← hd]
  exact H.congr_of_eventuallyEq heq

/-- The circulation of d arg along a closed smooth curve is 2π times
its topological winding, with the positive orientation convention. -/
theorem angular_integral_winding {f : ℝ → ℂ} (cf : ContDiff ℝ 1 f) (hf : f 0=f 1)
    (q : ℂ) (hne : ∀ t ∈ Icc (0:ℝ) 1, f t ≠ q) :
    (∫ t in (0:ℝ)..1, (deriv f t/(f t-q)).im) =
      2*Real.pi*(windingNumber (unitCurve f cf.continuous) q : ℝ) := by
  let γ := unitCurve f cf.continuous
  obtain ⟨L,hL⟩ := exists_isLogLiftOf (shiftedCurve γ q) (fun t => sub_ne_zero.mpr (hne _ t.2))
  let l (t : ℝ) := L (projIcc 0 1 zero_le_one t)
  have cl : Continuous l := L.continuous.comp continuous_projIcc
  have hval {t : ℝ} (ht : t ∈ Icc 0 1) : exp (l t) = f t-q := by
    have h := hL (⟨t,ht⟩ : I)
    change exp (L (projIcc 0 1 zero_le_one t)) = _
    rw [projIcc_of_mem zero_le_one ht]
    exact h
  have hder (t : ℝ) (ht : t ∈ Ioo 0 1) : HasDerivAt (fun x => (l x).im) (deriv f t/(f t-q)).im t := by
    have hd := log_lift_deriv (f := fun s => f s-q) ht cl.continuousAt
      ((cf.differentiable (by decide) t).sub_const q) (fun t ht => hval ht)
    simpa only [deriv_sub_const,Function.comp_def,Complex.imCLM_apply] using Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  have hc : ContinuousOn (fun t => (deriv f t/(f t-q)).im) (Icc 0 1) :=
    Complex.continuous_im.comp_continuousOn ((cf.continuous_deriv (by decide)).continuousOn.div
      (cf.continuous.sub continuous_const).continuousOn (fun t ht => sub_ne_zero.mpr (hne t ht)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (Complex.continuous_im.comp cl).continuousOn hder (hc.intervalIntegrable_of_Icc zero_le_one)
  have hspec := congrArg Complex.im (windingNumber_spec (γ := γ) (q := q) hf (fun t => hne t t.2) hL)
  have l₀ : l 0 = L 0 := congrArg L (Subtype.ext (by simp [Set.coe_projIcc]))
  have l₁ : l 1 = L 1 := congrArg L (Subtype.ext (by simp [Set.coe_projIcc]))
  rw [he]; change (l 1).im-(l 0).im = _; rw [l₀,l₁]
  simpa [Complex.mul_im,Complex.mul_re,γ] using hspec

/-- A nonzero scalar multiple of the positively oriented standard circle
has winding one about the origin. -/
theorem winding_scaled_circle (b : ℂ) (hb : b ≠ 0) :
    let γ : C(I,ℂ) := ⟨fun t => b*Complex.exp ((2*Real.pi*(t:ℝ):ℝ)*Complex.I),by fun_prop⟩
    windingNumber γ 0 = 1 := by
  intro γ
  let L : C(I,ℂ) := ⟨fun t => Complex.log b + ((2*Real.pi*(t:ℝ):ℝ):ℂ)*Complex.I,by fun_prop⟩
  have H : IsLogLiftOf L (shiftedCurve γ 0) := by
    intro t; change exp (Complex.log b + _)= b*Complex.exp _ - 0
    rw [Complex.exp_add,Complex.exp_log hb,sub_zero]
  have hspec := windingNumber_spec (γ := γ) (q := 0) (by simp [γ,Complex.exp_two_pi_mul_I])
    (fun t => mul_ne_zero hb (Complex.exp_ne_zero _)) H
  have hh := congrArg Complex.im hspec
  simp [L,Complex.mul_re,Complex.mul_im] at hh
  exact hh

end Muskat.Proof
