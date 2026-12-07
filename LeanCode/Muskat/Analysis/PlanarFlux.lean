module

public import Muskat.Analysis.WeakGradient

@[expose] public section

/-! Classical pullback of a divergence and its Dirichlet energy in the real complex plane. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff Laplacian

namespace Muskat.Proof

theorem clm_plane_coordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℂ →L[ℝ] E) (x : ℂ) : T x = x.re • T 1 + x.im • T Complex.I := by
  calc
    _ = T (x.re • (1:ℂ)+x.im • Complex.I) := congrArg T (by apply Complex.ext <;> simp)
    _ = _ := by simp only [map_add,map_smul]

/-- Two-dimensional signed Jacobian with respect to the orthonormal directions 1,i. -/
def planeArea (v w : ℂ) := v.re*w.im - w.re*v.im

theorem plane_cofactor_pair (D : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    D v*D (-Complex.I*w) + D w*D (Complex.I*v) =
      planeArea v w * ((D 1)^2+(D Complex.I)^2) := by
  rw [clm_plane_coordinates D v,clm_plane_coordinates D w,
    clm_plane_coordinates D (-Complex.I*w),clm_plane_coordinates D (Complex.I*v)]
  simp [planeArea,smul_eq_mul]; ring

theorem plane_cofactor_trace (H : ℂ →L[ℝ] ℂ →L[ℝ] ℝ) (v w : ℂ) :
    H v (-Complex.I*w) + H w (Complex.I*v) = planeArea v w * (H 1 1 + H Complex.I Complex.I) := by
  rw [clm_plane_coordinates H v,clm_plane_coordinates H w]
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  rw [clm_plane_coordinates (H 1) (-Complex.I*w),clm_plane_coordinates (H Complex.I) (-Complex.I*w),
    clm_plane_coordinates (H 1) (Complex.I*v),clm_plane_coordinates (H Complex.I) (Complex.I*v)]
  simp [planeArea,smul_eq_mul]; ring

def chartJacobian (F : ℂ → ℂ) (z : ℂ) := planeArea (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)

/-- Flux in the positive horizontal and positive vertical coordinate directions. -/
def fluxX (F : ℂ → ℂ) (V : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ V (F z) (-Complex.I*fderiv ℝ F z Complex.I)

def fluxY (F : ℂ → ℂ) (V : ℂ → ℝ) (z : ℂ) : ℝ :=
  fderiv ℝ V (F z) (Complex.I*fderiv ℝ F z 1)

/-- The pullback divergence of the cofactor flux is exactly Jacobian times Laplacian. -/
theorem piola_laplacian {F : ℂ → ℂ} {V : ℂ → ℝ} {z : ℂ} (hF : ContDiffAt ℝ 2 F z)
    (hV : ContDiffAt ℝ 2 V (F z)) :
    fderiv ℝ (fluxX F V) z 1 + fderiv ℝ (fluxY F V) z Complex.I = chartJacobian F z*(Δ V) (F z) := by
  let D := fderiv ℝ V (F z)
  let A := fderiv ℝ F z
  let H := fderiv ℝ (fderiv ℝ V) (F z)
  let J := fderiv ℝ (fderiv ℝ F) z
  have hf := hF.differentiableAt (by decide)
  have hj := (hF.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have hh := (hV.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have eval (c e v : ℂ) :
      fderiv ℝ (fun w : ℂ => fderiv ℝ V (F w) (c*fderiv ℝ F w e)) z v =
        D (c * (J v e)) + H (A v) (c*(A e)) := by
    let B (w : ℂ) := fderiv ℝ V (F w)
    let T (w : ℂ) := fderiv ℝ F w e
    have hB := hh.hasFDerivAt.comp z hf.hasFDerivAt
    have hT := ((ContinuousLinearMap.apply ℝ ℂ e).hasFDerivAt.comp z hj.hasFDerivAt).const_mul c
    have E := (hB.clm_apply hT).fderiv
    have E' := congrArg (fun l : ℂ →L[ℝ] ℝ => l v) E
    simpa [D,H,J,A,B,T,Function.comp_def] using E'
  have HX := eval (-Complex.I) Complex.I 1
  have HY := eval Complex.I 1 Complex.I
  change fderiv ℝ (fun w : ℂ => fderiv ℝ V (F w) (-Complex.I*fderiv ℝ F w Complex.I)) z 1 +
    fderiv ℝ (fun w : ℂ => fderiv ℝ V (F w) (Complex.I*fderiv ℝ F w 1)) z Complex.I = _
  rw [HX,HY,laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_fin_one]
  have hsym : J 1 Complex.I = J Complex.I 1 := hF.isSymmSndFDerivAt (by norm_num) _ _
  rw [hsym,neg_mul,map_neg]
  have hh := plane_cofactor_trace H (A 1) (A Complex.I)
  change _ = planeArea (A 1) (A Complex.I) * (H 1 1 + H Complex.I Complex.I)
  linarith

/-- The flux pairs with the pullback gradient to give the physical Dirichlet density. -/
theorem cofactor_energy {F : ℂ → ℂ} {V : ℂ → ℝ} {z : ℂ} (hF : DifferentiableAt ℝ F z)
    (hV : DifferentiableAt ℝ V (F z)) :
    fderiv ℝ (V ∘ F) z 1 * fluxX F V z + fderiv ℝ (V ∘ F) z Complex.I * fluxY F V z =
      chartJacobian F z * gradientPair V V (F z) := by
  rw [fderiv_comp _ hV hF]
  simpa only [chartJacobian, gradientPair,spatialD,fluxX,fluxY,ContinuousLinearMap.comp_apply, pow_two] using
    plane_cofactor_pair (fderiv ℝ V (F z)) (fderiv ℝ F z 1) (fderiv ℝ F z Complex.I)

end Muskat.Proof
