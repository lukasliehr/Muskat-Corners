module

public import Muskat.Two.ScaleTransmission
public import Muskat.Two.Wedge

@[expose] public section

/-! Reflection across the horizontal axis transports both components of
the weak gradient. The two phase coefficients exchange across a graph,
up to its area-zero boundary. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace ContinuousLinearMap Complex
open scoped Topology ContDiff ComplexConjugate

namespace Muskat.Two

theorem conj_memLp_compact {E : Type*} [NormedAddCommGroup E] {f : ℂ → E}
    (hf : ∀ K : Set ℂ, IsCompact K → MemLp f 2 (volume.restrict K)) {K : Set ℂ} (hK : IsCompact K) :
    MemLp (fun z => f (conj z)) 2 (volume.restrict K) := by
  let L := conj ⁻¹' K
  have hc : IsCompact L := Complex.conjCLE.toHomeomorph.isCompact_preimage.mpr hK
  have hm := (hf L hc).comp_measurePreserving (Complex.conjLIE.measurePreserving.restrict_preimage hc.measurableSet)
  have he : conj ⁻¹' L = K := Set.ext fun z => by change conj (conj z) ∈ K ↔ _; rw [conj_conj]
  rwa [show (Complex.conjLIE : ℂ → ℂ) ⁻¹' L = K from he] at hm

theorem integral_conj (f : ℂ → ℝ) : (∫ z, f (conj z)) = ∫ z,f z :=
  Complex.conjLIE.measurePreserving.integral_comp Complex.conjCLE.toHomeomorph.measurableEmbedding f

theorem conj_test {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) : IsTestOn univ (φ ∘ conj) :=
  ⟨hφ.1.comp Complex.conjCLE.contDiff,hφ.2.1.comp_homeomorph Complex.conjCLE.toHomeomorph,subset_univ _⟩

theorem conj_test_deriv {φ : ℂ → ℝ} (hφ : IsTestOn univ φ) (z e : ℂ) :
    fderiv ℝ (φ ∘ conj) z e = fderiv ℝ φ (conj z) (conj e) :=
  congrArg (fun L : ℂ →L[ℝ] ℝ => L e) (((hφ.1.differentiable (by simp) _).hasFDerivAt.comp z Complex.conjCLE.hasFDerivAt).fderiv)

theorem WeakSpatialGradient.reflect {u : ℂ → ℝ} {D : ℂ → ℂ} (hu : WeakSpatialGradient u D) :
    WeakSpatialGradient (fun z => u (conj z)) (fun z => conj (D (conj z))) := by
  refine ⟨fun K hK => ⟨conj_memLp_compact (fun K hK => (hu.1 K hK).1) hK,
    (conj_memLp_compact (fun K hK => (hu.1 K hK).2) hK).continuousLinearMap_comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)⟩,?_⟩
  intro φ hφ
  obtain ⟨hx,hy⟩ := hu.2 _ (conj_test hφ)
  have he (f g : ℂ → ℝ) : (∫ z,f (conj z)*g z) = ∫ z,f z*g (conj z) := by
    have hh := integral_conj (fun z => f (conj z)*g z)
    simpa only [conj_conj] using hh.symm
  simp only [spatialD,conj_test_deriv hφ,map_one,Complex.conj_I,map_neg,mul_neg,integral_neg,Function.comp_apply] at hx hy
  constructor
  · rw [he u (spatialD 1 φ),show (fun z => (conj (D (conj z))).re*φ z)=(fun z => (D (conj z)).re*φ z) from rfl,he (fun z => (D z).re) φ]
    exact hx
  · simp only [Complex.conj_im,neg_mul,integral_neg,neg_neg,he u (spatialD Complex.I φ),he (fun z => (D z).im) φ]
    exact neg_injective hy

theorem WeakSpatialGradient.congr_field {u : ℂ → ℝ} {D E : ℂ → ℂ} (h : WeakSpatialGradient u D) (he : D =ᵐ[volume] E) :
    WeakSpatialGradient u E := by
  refine ⟨fun K hK => ⟨(h.1 K hK).1,(h.1 K hK).2.ae_eq (ae_restrict_of_ae he)⟩,?_⟩
  intro φ hφ
  have hcmp (A : ℂ →L[ℝ] ℝ) : (∫ z,A (E z)*φ z) = ∫ z,A (D z)*φ z :=
    integral_congr_ae (he.symm.mono fun z hx => congrArg (fun d => A d*φ z) hx)
  obtain ⟨H,H'⟩ := h.2 φ hφ
  exact ⟨H.trans (congrArg Neg.neg (hcmp Complex.reCLM)).symm,H'.trans (congrArg Neg.neg (hcmp Complex.imCLM)).symm⟩

theorem phase_reflect_ae {g : ℝ → ℝ} (hg : Continuous g) (l h : ℝ) :
    ∀ᵐ z : ℂ, phaseValue g l h (conj z) = phaseValue (-g) h l z := by
  have hz : ∀ᵐ z : ℂ, z.im ≠ -g z.re := by simpa [ae_iff] using volume_graph_zero hg.neg.measurable
  filter_upwards [hz] with z hn
  change (if -z.im < g z.re then l else h) = (if z.im < -g z.re then h else l)
  rcases lt_or_gt_of_ne hn with hh|hh
  · rw [if_pos hh,if_neg (by linarith)]
  · rw [if_neg hh.not_gt,if_pos (by linarith)]

theorem reflected_conjugate {u v : ℂ → ℝ} {D : ℂ → ℂ} {g : ℝ → ℝ} (hg : Continuous g) (l h : ℝ)
    (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v (conjugateGradient (phaseValue g l h) D)) :
    let E := fun z => conj (D (conj z))
    WeakSpatialGradient (fun z => u (conj z)) E ∧
    WeakSpatialGradient (fun z => -v (conj z)) (conjugateGradient (phaseValue (-g) h l) E) := by
  refine ⟨hu.reflect,(hv.reflect.neg).congr_field ?_⟩
  filter_upwards [phase_reflect_ae hg l h] with z hz
  simp only [Pi.neg_apply,conjugateGradient,Complex.real_smul,map_mul,Complex.conj_ofReal,Complex.conj_I,hz]
  ring

end Muskat.Two
