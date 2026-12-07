module

public import Muskat.One.Spatial

@[expose] public section

/-! # Quadratic spatial rescaling of the weak obstacle equation -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- The physical point represented by the rescaled coordinate `z`. -/
def scalePoint (c : ℂ) (r : ℝ) (z : ℂ) := c + r • z

/-- The natural quadratic rescaling of an obstacle solution. -/
def rescaleField (u : ℂ → ℝ) (c : ℂ) (r : ℝ) (z : ℂ) := u (scalePoint c r z) / r^2

/-- Vertically and horizontally centered scale change of a graph. -/
def rescaleGraph (g : ℝ → ℝ) (c : ℂ) (r x : ℝ) := (g (c.re+r*x)-c.im)/r

theorem below_rescaleGraph {g : ℝ → ℝ} (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    z ∈ below (rescaleGraph g c r) ↔ scalePoint c r z ∈ below g := by
  change z.im < (g (c.re+r*z.re)-c.im)/r ↔ _
  rw [lt_div_iff₀ hr]
  simp only [scalePoint,below,mem_setOf_eq,Complex.add_im,Complex.add_re,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
  constructor <;> intro h <;> linarith

theorem spatialD_scale {φ : ℂ → ℝ} (hφ : Differentiable ℝ φ) (v : ℂ) (r : ℝ) :
    spatialD v (fun z : ℂ => φ (r • z)) = fun z => r * spatialD v φ (r • z) := by
  funext z
  have hd := (hφ (r • z)).hasFDerivAt.comp (f := fun z : ℂ => r • z) z ((hasFDerivAt_id z).const_smul r)
  change fderiv ℝ (fun z : ℂ => φ (r • z)) z v = _
  have he := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) hd.fderiv
  change fderiv ℝ (φ ∘ fun z : ℂ => r • z) z v = _
  rw [hd.fderiv]
  simp [spatialD]

/-- Pullback of the Laplacian under a real dilation. -/
theorem laplacian_scale {φ : ℂ → ℝ} (hφ : ContDiff ℝ 2 φ) (r : ℝ) (z : ℂ) :
    (Δ (fun y : ℂ => φ (r • y))) z = r^2 * (Δ φ) (r • z) := by
  have hψ : ContDiff ℝ 2 (fun y : ℂ => φ (r • y)) := hφ.comp (contDiff_id.const_smul r)
  rw [laplacian_eq_spatialD (hψ.contDiffAt (x := z)), laplacian_eq_spatialD (hφ.contDiffAt (x := r • z))]
  have twice (v : ℂ) : spatialD v (spatialD v (fun y : ℂ => φ (r • y))) z =
      r^2 * spatialD v (spatialD v φ) (r • z) := by
    have hd : Differentiable ℝ (spatialD v φ) := fun y =>
      (spatialD_contDiffAt (hφ.contDiffAt (x := y)) (m := 1) (by decide) v).differentiableAt (by decide)
    have he := spatialD_scale hd v r
    rw [spatialD_scale (hφ.differentiable (by decide))]
    change fderiv ℝ (fun y : ℂ => r * spatialD v φ (r • y)) z v = _
    rw [fderiv_const_mul (a := fun y : ℂ => spatialD v φ (r • y)) ((hd.comp (differentiable_id.const_smul r)) z) r]
    change r * (spatialD v (fun y => spatialD v φ (r • y)) z) = _
    rw [he]
    ring
  rw [twice,twice,mul_add]

theorem WeakLap.rescale {u g : ℂ → ℝ} (hu : WeakLap univ u g) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    WeakLap univ (rescaleField u c r) (g ∘ scalePoint c r) := by
  intro φ hφ
  let ψ := fun z : ℂ => φ (r⁻¹ • z)
  have hψ : IsTestOn univ ψ := ⟨hφ.1.comp (contDiff_id.const_smul _),
    hφ.2.1.comp_homeomorph (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')),subset_univ _⟩
  have HE := (hu.translate c) ψ hψ
  simp only [setIntegral_univ] at HE ⊢
  let U (z : ℂ) := u (z+c) * (Δ ψ) z
  let G (z : ℂ) := g (z+c) * ψ z
  have he : (∫ z, U (r • z)) = ∫ z, G (r • z) := by
    rw [Measure.integral_comp_smul volume U r,Measure.integral_comp_smul volume G r]
    exact congrArg (_ • ·) HE
  have h₂ : ContDiff ℝ 2 φ := hφ.1.of_le (by decide)
  simpa only [U,G,ψ,laplacian_scale h₂,inv_smul_smul₀ hr.ne',rescaleField,scalePoint,Function.comp_apply,
    add_comm c,div_eq_mul_inv,inv_pow,mul_assoc,mul_left_comm,mul_comm] using he

end Muskat.Proof
