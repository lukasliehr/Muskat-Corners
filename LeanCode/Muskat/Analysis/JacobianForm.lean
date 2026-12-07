module

public import Muskat.Analysis.GreenIdentity

@[expose] public section

/-! # The angular primitive for a smooth radial Jacobian test -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric
open scoped Topology ContDiff
namespace Muskat.Proof

/-- A radial density is written f(|w|²). The primitive h(|w|²) times
x dy − y dx has exterior derivative f(|w|²) dx ∧ dy. -/
def radialPrimitive (f : ℝ → ℝ) (s : ℝ) :=
  if s=0 then f 0/2 else (∫ t in 0..s, f t)/(2*s)

theorem radialPrimitive_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h₀ : f =ᶠ[𝓝 0] fun _ => f 0) : ContDiff ℝ ∞ (radialPrimitive f) := by
  let F (s : ℝ) := ∫ t in 0..s, f t
  have H (s : ℝ) : HasDerivAt F (f s) s := (hf.continuous.integral_hasStrictDerivAt 0 s).hasDerivAt
  have cF : ContDiff ℝ ∞ F := contDiff_infty_iff_deriv.mpr ⟨fun s => (H s).differentiableAt,
    (funext fun s => (H s).deriv : deriv F = f) ▸ hf⟩
  apply contDiff_iff_contDiffAt.mpr
  intro t
  rcases eq_or_ne t 0 with rfl | ht
  · obtain ⟨r,hr,hf'⟩ := Metric.mem_nhds_iff.mp h₀
    apply (contDiffAt_const (c := f 0/2)).congr_of_eventuallyEq
    filter_upwards [ball_mem_nhds (0:ℝ) hr] with u hu
    by_cases hz : u=0
    · simp [radialPrimitive,hz]
    · have hJ : uIcc 0 u ⊆ ball (0:ℝ) r := (convex_ball (0:ℝ) r).ordConnected.uIcc_subset (mem_ball_self hr) hu
      have he := intervalIntegral.integral_congr (μ := (volume : Measure ℝ)) (fun s hs => hf' (hJ hs))
      change (∫ s in 0..u, f s) = ∫ _ in 0..u, f 0 at he
      simp only [radialPrimitive,if_neg hz,he,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      field_simp [hz]
  · apply (cF.contDiffAt.div (contDiffAt_const.mul contDiffAt_id) (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) ht)).congr_of_eventuallyEq
    filter_upwards [isOpen_ne.mem_nhds ht] with u hu
    simp [radialPrimitive,hu,F]

theorem radialPrimitive_identity {f : ℝ → ℝ} (hf : Continuous f) (s : ℝ) :
    2*(radialPrimitive f s+s*deriv (radialPrimitive f) s)=f s := by
  by_cases hs : s=0
  · simp [hs,radialPrimitive]; ring
  let F (t : ℝ) := ∫ x in 0..t, f x
  have H := (hf.integral_hasStrictDerivAt 0 s).hasDerivAt.div
    ((hasDerivAt_id s).const_mul 2) (mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) hs)
  have he : radialPrimitive f =ᶠ[𝓝 s] (fun t => F t/(2*t)) := by
    filter_upwards [isOpen_ne.mem_nhds hs] with t ht; simp [radialPrimitive,ht,F]
  rw [he.deriv_eq]
  have Hd : deriv (fun t => F t/(2*t)) s = (f s*(2*s)-F s*(2*1))/(2*s)^2 := H.deriv
  rw [Hd,he.eq_of_nhds]
  field_simp [hs]; ring

/-- The pullback of a radial primitive in the direction e. -/
def angularForm (A : ℝ → ℝ) (f g : ℂ → ℝ) (e z : ℂ) :=
  A (f z^2+g z^2) * (f z*spatialD e g z-g z*spatialD e f z)

def mapJacobian (f g : ℂ → ℝ) (z : ℂ) :=
  spatialD 1 f z*spatialD I g z-spatialD I f z*spatialD 1 g z

theorem mixed_spatialD {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (e d z : ℂ) :
    spatialD d (spatialD e f) z = spatialD e (spatialD d f) z := by
  have h := (hf.fderiv_right (m := 1) (by decide)).differentiable (by decide) z
  change fderiv ℝ (fun x => fderiv ℝ f x e) z d = fderiv ℝ (fun x => fderiv ℝ f x d) z e
  simp only [fderiv_clm_apply h (differentiableAt_const _)]
  simpa using hf.contDiffAt.isSymmSndFDerivAt (by simp) d e

theorem angularForm_contDiff {A : ℝ → ℝ} {f g : ℂ → ℝ} (hA : ContDiff ℝ 1 A)
    (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g) (e : ℂ) : ContDiff ℝ 1 (angularForm A f g e) := by
  have h₁ := cf.of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have h₂ := cg.of_le (by decide : (1:ℕ∞ω) ≤ 2)
  have df : ContDiff ℝ 1 (spatialD e f) := (cf.fderiv_right (by decide)).clm_apply contDiff_const
  have dg : ContDiff ℝ 1 (spatialD e g) := (cg.fderiv_right (by decide)).clm_apply contDiff_const
  exact (hA.comp ((h₁.pow 2).add (h₂.pow 2))).mul ((h₁.mul dg).sub (h₂.mul df))

/-- Cartesian exterior differentiation of the pulled-back one-form.
This algebraic identity also applies in the (radius,angle) parameter plane. -/
theorem angularForm_curl {A : ℝ → ℝ} {f g : ℂ → ℝ} (hA : Differentiable ℝ A)
    (cf : ContDiff ℝ 2 f) (cg : ContDiff ℝ 2 g) (z : ℂ) :
    spatialD 1 (angularForm A f g I) z - spatialD I (angularForm A f g 1) z =
      2*(A (f z^2+g z^2)+(f z^2+g z^2)*deriv A (f z^2+g z^2))*mapJacobian f g z := by
  let T (z : ℂ) := f z^2+g z^2
  have df := (cf.differentiable (by decide) z).hasFDerivAt
  have dg := (cg.differentiable (by decide) z).hasFDerivAt
  have dt := (df.pow 2).add (dg.pow 2)
  have dA := (hA (T z)).hasDerivAt.comp_hasFDerivAt z dt
  have work (e v : ℂ) : spatialD v (angularForm A f g e) z =
      deriv A (T z)*(2*f z*spatialD v f z+2*g z*spatialD v g z)*(f z*spatialD e g z-g z*spatialD e f z)
      + A (T z)*(spatialD v f z*spatialD e g z+f z*spatialD v (spatialD e g) z-
        (spatialD v g z*spatialD e f z+g z*spatialD v (spatialD e f) z)) := by
    have ddf := ((spatialD_contDiffAt (x := z) cf.contDiffAt (m := 1) (by decide) e).differentiableAt (by decide)).hasFDerivAt
    have ddg := ((spatialD_contDiffAt (x := z) cg.contDiffAt (m := 1) (by decide) e).differentiableAt (by decide)).hasFDerivAt
    have H := (dA.mul ((df.mul ddg).sub (dg.mul ddf))).fderiv
    change (fderiv ℝ _ z) v = _
    rw [show fderiv ℝ (angularForm A f g e) z = _ from H]
    simp [T,spatialD,ContinuousLinearMap.smul_apply,smul_eq_mul]
    <;> ring
  rw [work,work,mixed_spatialD cf I 1 z,mixed_spatialD cg I 1 z]
  dsimp only [T,mapJacobian]; ring

end Muskat.Proof
