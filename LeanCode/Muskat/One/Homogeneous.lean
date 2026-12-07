module

public import Muskat.One.TangentData

@[expose] public section

/-! # The complex gradient of a homogeneous obstacle profile -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- Degree-two homogeneity with respect to the origin and positive real dilations. -/
def HomogeneousQuadratic (u : ℂ → ℝ) : Prop := ∀ r > (0:ℝ), ∀ z, u (r • z) = r^2*u z

/-- The complex representation of the real differential, `uₓ − i uᵧ`. -/
def complexGradient (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 : ℝ) - Complex.I * (fderiv ℝ u z Complex.I : ℝ)

theorem complexGradient_continuous {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) : Continuous (complexGradient u) := by
  have hd := hu.continuous_fderiv (by decide)
  exact (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)).sub
    (continuous_const.mul (Complex.continuous_ofReal.comp (hd.clm_apply continuous_const)))

theorem homogeneous_gradient {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hh : HomogeneousQuadratic u)
    {r : ℝ} (hr : 0 < r) (z v : ℂ) : fderiv ℝ u (r • z) v = r * fderiv ℝ u z v := by
  have H := ((hu.differentiable (by decide) (r • z)).hasFDerivAt.comp (f := fun z : ℂ => r • z) z
    ((hasFDerivAt_id z).const_smul r)).fderiv
  have he : u ∘ (fun w : ℂ => r • w) = fun w => r^2*u w := funext (hh r hr)
  rw [he, fderiv_const_mul (hu.differentiable (by decide) z)] at H
  have Hv := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) H
  simp only [smul_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_smul,smul_eq_mul] at Hv
  apply mul_left_cancel₀ hr.ne'
  linarith

theorem homogeneous_complexGradient {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hh : HomogeneousQuadratic u)
    {r : ℝ} (hr : 0 < r) (z : ℂ) : complexGradient u (r • z) = r • complexGradient u z := by
  unfold complexGradient
  rw [homogeneous_gradient hu hh hr,homogeneous_gradient hu hh hr]
  simp only [Complex.ofReal_mul,Complex.real_smul]
  ring

/-- Euler's identity by differentiation along a ray. -/
theorem homogeneous_euler {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (hh : HomogeneousQuadratic u) (z : ℂ) :
    fderiv ℝ u z z = 2*u z := by
  have hline : HasDerivAt (fun r : ℝ => r • z) z 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const z
  have h := (hu.differentiable (by decide) ((1:ℝ) • z)).hasFDerivAt.comp_hasDerivAt 1 hline
  have he : (fun r : ℝ => r^2*u z) =ᶠ[𝓝 1] u ∘ (fun r : ℝ => r • z) := by
    filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr using (hh r hr z).symm
  have H := (h.congr_of_eventuallyEq he).unique ((hasDerivAt_pow 2 (1:ℝ)).mul_const (u z))
  simpa using H

/-- A degree-one homogeneous complex function, holomorphic on a connected open
sector, agrees with a complex linear map throughout the closed sector. -/
theorem homogeneous_holomorphic_linear {G : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hcU : IsPreconnected U)
    (h0 : 0 ∉ U) (cg : Continuous G) (hg : AnalyticOnNhd ℂ G U)
    (hh : ∀ r > (0:ℝ), ∀ z, G (r • z) = r • G z) : ∃ A : ℂ, EqOn G (fun z => A*z) (closure U) := by
  by_cases hn : U.Nonempty
  · obtain ⟨p,hp⟩ := hn
    have he (z : ℂ) (hz : z ∈ U) : z * deriv G z = G z := by
      have hl : HasDerivAt (fun r : ℝ => r • z) z 1 := by simpa using (hasDerivAt_id (1:ℝ)).smul_const z
      have hG := (hg z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hG' : HasFDerivAt G ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G z)).restrictScalars ℝ) ((1:ℝ) • z) := by simpa using hG
      have H := hG'.comp_hasDerivAt 1 hl
      have H' : (fun r : ℝ => r • G z) =ᶠ[𝓝 1] G ∘ (fun r : ℝ => r • z) := by
        filter_upwards [Ioi_mem_nhds zero_lt_one] with r hr using (hh r hr z).symm
      simpa using (H.congr_of_eventuallyEq H').unique ((hasDerivAt_id (1:ℝ)).smul_const (G z))
    let F (z : ℂ) := G z / z
    have hd {z : ℂ} (hz : z ∈ U) : HasDerivAt F 0 z := by
      have zn : z ≠ 0 := fun h => h0 (h ▸ hz)
      have H := (hg z hz).differentiableAt.hasDerivAt.fun_div (hasDerivAt_id z) zn
      have heq : (deriv G z * z - 1 * G z) / z ^ 2 = 0 := by rw [mul_comm (deriv G z), he z hz,one_mul,sub_self,zero_div]
      simpa [F, id_eq,heq,mul_comm (deriv G z),he z hz] using H
    obtain ⟨A,hA⟩ := hU.exists_is_const_of_deriv_eq_zero hcU
      (fun z hz => (hd hz).differentiableAt.differentiableWithinAt) (fun z hz => (hd hz).deriv)
    refine ⟨A,EqOn.closure (s := U) ?_ cg (continuous_const.mul continuous_id)⟩
    intro z hz
    exact (div_eq_iff (fun he => h0 (he ▸ hz))).mp (hA z hz)
  · simp [Set.not_nonempty_iff_eq_empty.mp hn]

/-- On a connected region of constant source a quadratic homogeneous profile's
complex gradient has two real-linear terms. -/
theorem homogeneous_gradient_on_phase {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (hom : HomogeneousQuadratic u)
    {U : Set ℂ} (hU : IsOpen U) (hcon : IsPreconnected U) (h0 : 0 ∉ U) (k : ℝ)
    (hw : WeakLap U u (fun _ => k)) : ∃ A : ℂ, ∀ z ∈ closure U,
      complexGradient u z = A*z + (k*z.re : ℝ) := by
  let q (z : ℂ) := k/2*z.re^2
  have hq : ContDiff ℝ 2 (fun z : ℂ => z.re^2) := Complex.reCLM.contDiff.pow 2
  have H := weakLap_of_contDiffAt hU.measurableSet (fun _ _ => hq.contDiffAt)
  rw [show Δ (fun z : ℂ => z.re^2) = fun _ => 2 from funext laplacian_re_sq] at H
  have wk : WeakLap U q (fun _ => k) := by
    change WeakLap U (fun z : ℂ => k/2*z.re^2) _
    simpa [Pi.smul_def] using H.smul (k/2)
  have cq : ContDiff ℝ 1 q := (contDiff_const.mul (hq.of_le (by decide)))
  have wzero : WeakLap U (u-q) 0 := by
    simpa using hw.sub wk cu.continuous.locallyIntegrable cq.continuous.locallyIntegrable
      continuous_const.locallyIntegrable continuous_const.locallyIntegrable
  have hharm := harmonic_of_weakLap_zero hU (cu.continuous.sub cq.continuous).continuousOn wzero
  have hgrad z : complexGradient (u-q) z = complexGradient u z - ((k*z.re : ℝ) : ℂ) := by
    have Q := (((hasDerivAt_pow 2 z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).const_mul (k/2)).fderiv
    change fderiv ℝ q z = _ at Q
    simp [complexGradient,fderiv_sub (cu.differentiable (by decide) z) (cq.differentiable (by decide) z), Q,
      Complex.ofReal_mul]
    ring
  have hh (r : ℝ) (hr : 0 < r) (z : ℂ) : complexGradient (u-q) (r • z) = r • complexGradient (u-q) z := by
    rw [hgrad,hgrad,homogeneous_complexGradient cu hom hr,Complex.smul_re]
    simp only [smul_eq_mul,Complex.real_smul,Complex.ofReal_mul]
    ring
  obtain ⟨A,hA⟩ := homogeneous_holomorphic_linear hU hcon h0 (complexGradient_continuous (cu.sub cq))
    (fun z hz => HarmonicAt.analyticAt_complex_partial (hharm z hz)) hh
  exact ⟨A,fun z hz => sub_eq_iff_eq_add.mp ((hgrad z).symm.trans (hA hz))⟩

end Muskat.Proof
