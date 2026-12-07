module

public import Muskat.Two.AngularInverse

@[expose] public section

/-! # The angular Hilbert basis and spectral truncation -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric unitInterval Submodule
open scoped ENNReal NNReal Topology BoundedContinuousFunction symmDiff

namespace Muskat.Two.AngularInverse

variable (μ ν : Measure I) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [NullSingletonClass μ] [ν.IsOpenPosMeasure]

abbrev eig (v : ℝ) := Module.End.eigenspace (inverse μ ν).toLinearMap v

instance finiteEig (v : ℝ) : FiniteDimensional ℝ (eig μ ν v) := by
  rcases eq_or_ne v 0 with rfl|h
  · have H : eig μ ν 0 = ⊥ := Module.End.eigenspace_zero _ |>.trans
      (LinearMap.ker_eq_bot.mpr (inverse_injective μ ν))
    rw [H];infer_instance
  · exact finite_eigenspace μ ν h

abbrev BasisIndex := (v : ℝ) × Fin (Module.finrank ℝ (eig μ ν v))

def eigenvector (i : BasisIndex μ ν) : MeanZero μ := stdOrthonormalBasis ℝ (eig μ ν i.1) i.2

theorem eigenvector_orthonormal : Orthonormal ℝ (eigenvector μ ν) :=
  (inverse_positive μ ν).isSymmetric.orthogonalFamily_eigenspaces.orthonormal_sigma_orthonormal
    (v_family := fun v => (stdOrthonormalBasis ℝ (eig μ ν v) : Fin _ → eig μ ν v)) (fun v => (stdOrthonormalBasis ℝ (eig μ ν v)).orthonormal)

theorem eigenvector_mem (i : BasisIndex μ ν) : eigenvector μ ν i ∈ eig μ ν i.1 :=
  (stdOrthonormalBasis ℝ (eig μ ν i.1) i.2).2

theorem eigenvector_norm (i : BasisIndex μ ν) : ‖eigenvector μ ν i‖ = 1 :=
  (eigenvector_orthonormal μ ν).1 i

theorem eigenvector_value_pos (i : BasisIndex μ ν) : 0 < i.1 :=
  positive_eigenvalue μ ν ⟨eigenvector_mem μ ν i,(eigenvector_orthonormal μ ν).ne_zero i⟩

theorem eigenvector_spans : (span ℝ (range (eigenvector μ ν)))ᗮ = ⊥ := by
  apply le_antisymm _ bot_le
  rw [← complete_eigenspaces μ ν]
  apply Submodule.orthogonal_le
  apply iSup_le
  intro v
  let b := stdOrthonormalBasis ℝ (eig μ ν v)
  have he := (b.toBasis.span_eq).symm
  change ⊤ = span ℝ (range fun i => b i) at he
  change eig μ ν v ≤ _
  rw [← (eig μ ν v).map_subtype_top, he, Submodule.map_span]
  apply Submodule.span_mono
  rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
  exact ⟨⟨v,i⟩,rfl⟩

def angularBasis : HilbertBasis (BasisIndex μ ν) ℝ (MeanZero μ) :=
  HilbertBasis.mkOfOrthogonalEqBot (eigenvector_orthonormal μ ν) (eigenvector_spans μ ν)

@[simp] theorem angularBasis_apply (i : BasisIndex μ ν) : angularBasis μ ν i = eigenvector μ ν i := by
  change (HilbertBasis.mkOfOrthogonalEqBot _ _ : HilbertBasis _ ℝ _) i = _
  rw [HilbertBasis.coe_mkOfOrthogonalEqBot]

theorem parseval (f : MeanZero μ) :
    ∑' i : BasisIndex μ ν, inner ℝ (eigenvector μ ν i) f ^2 = ‖f‖^2 := by
  simpa only [real_inner_comm f,angularBasis_apply,← sq,real_inner_self_eq_norm_sq] using
    (angularBasis μ ν).tsum_inner_mul_inner f f

/-- Only finitely many basis vectors have inverse eigenvalue above any fixed
positive bound (equivalently, cone degree below a fixed bound). -/
theorem finite_above {d : ℝ} (hd : 0 < d) : {i : BasisIndex μ ν | d ≤ i.1}.Finite := by
  classical
  let T := inverse μ ν
  let e := eigenvector μ ν
  have hc := (inverse_compact μ ν).isCompact_closure_image_closedBall (f := T.toLinearMap) 1
  obtain ⟨s,hs,hcover⟩ := Metric.totallyBounded_iff.mp hc.totallyBounded (d/3) (by linarith)
  have hchosen (i : BasisIndex μ ν) : ∃ a ∈ s, dist (T (e i)) a < d/3 := by
    have H := hcover (subset_closure ⟨e i,mem_closedBall_zero_iff.mpr (eigenvector_norm μ ν i).le,rfl⟩)
    simpa [mem_ball] using H
  choose c hc₁ hc₂ using hchosen
  apply hs.of_injOn (f := c) (fun i _ => hc₁ i)
  intro i hi j hj hij
  by_contra hn
  have horth := (eigenvector_orthonormal μ ν).2 hn
  change inner ℝ (e i) (e j) = 0 at horth
  have hco : inner ℝ (e i) (T (e i)-T (e j)) = i.1 := by
    have h₁ := Module.End.mem_eigenspace_iff.mp (eigenvector_mem μ ν i)
    have h₂ := Module.End.mem_eigenspace_iff.mp (eigenvector_mem μ ν j)
    change T (e i)=_ at h₁
    change T (e j)=_ at h₂
    rw [h₁,h₂,inner_sub_right,real_inner_smul_right,real_inner_smul_right,horth,real_inner_self_eq_norm_sq,eigenvector_norm]
    ring
  have hb := abs_real_inner_le_norm (e i) (T (e i)-T (e j))
  rw [hco,abs_of_pos (eigenvector_value_pos μ ν i),eigenvector_norm,one_mul,← dist_eq_norm] at hb
  have ht := dist_triangle (T (e i)) (c i) (T (e j))
  rw [hij,dist_comm (c j)] at ht
  change d ≤ i.1 at hi
  linarith [hij ▸ hc₂ i,hc₂ j]

end Muskat.Two.AngularInverse
