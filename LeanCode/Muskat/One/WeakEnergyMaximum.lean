module

public import Muskat.One.ObstacleBounds

@[expose] public section

/-! # A weak maximum principle with a Dirichlet lift

The positive-part test is smoothed in the value variable. Smooth jets
approximating the energy field produce genuine compactly supported tests.
Their gradient norms vanish by the subharmonic inequality and Poincaré
then forces the positive part of the limiting field to vanish.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff Gradient
namespace Muskat.Proof

abbrev GlobalTest := 𝓓((⊤ : Opens ℂ),ℝ)

def positiveDirection {U : Opens ℂ} (l : GlobalTest)
    (hl : tsupport (transitionPrimitive ∘ l) ⊆ U) (φ : 𝓓(U,ℝ)) : 𝓓(U,ℝ) := by
  let f := l + extendTest φ
  have hc : HasCompactSupport (transitionPrimitive ∘ f) :=
    f.hasCompactSupport.comp_left (transitionPrimitive_zero le_rfl)
  have hsup : tsupport (transitionPrimitive ∘ f) ⊆ tsupport (transitionPrimitive ∘ l) ∪ tsupport (φ : ℂ → ℝ) := by
    apply closure_minimal _ ((isClosed_tsupport _).union (isClosed_tsupport _))
    intro z hz
    by_contra hn
    obtain ⟨hl',hφ⟩ := not_or.mp hn
    apply hz
    change transitionPrimitive (l z+φ z) = 0
    rw [image_eq_zero_of_notMem_tsupport hφ,add_zero]
    exact (image_eq_zero_of_notMem_tsupport hl' : (transitionPrimitive ∘ l) z = 0)
  exact ⟨transitionPrimitive ∘ f,transitionPrimitive_smooth.comp f.contDiff,hc,
    hsup.trans (union_subset hl φ.tsupport_subset)⟩

theorem gradient_positiveDirection {U : Opens ℂ} (l : GlobalTest) (hl) (φ : 𝓓(U,ℝ)) (z : ℂ) :
    ∇ (positiveDirection l hl φ : ℂ → ℝ) z =
      Real.smoothTransition ((l+extendTest φ) z) • ∇ (l+extendTest φ : GlobalTest) z := by
  let f := l+extendTest φ
  have H := (transitionPrimitive_deriv (f z)).comp_hasFDerivAt z ((f.contDiff.differentiable (by simp) z).hasFDerivAt)
  change (toDual ℝ ℂ).symm (fderiv ℝ (transitionPrimitive ∘ f) z) = _
  rw [H.fderiv,map_smulₛₗ]; rfl

/-- Weak maximum principle for a subharmonic energy field whose lift
has its entire positive support compactly contained in the domain. -/
theorem affine_weak_maximum {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B) (hUB : ↑U ⊆ B)
    (l : GlobalTest) (hl : tsupport (transitionPrimitive ∘ l) ⊆ U) {v : EnergyPair}
    (hv : v ∈ affineEnergy U (testJet ⊤ l))
    (hsub : ∀ φ : 𝓓(U,ℝ), (∀ z, 0 ≤ φ z) → inner ℝ v.2 (testJet U φ).2 ≤ 0) : v.1 ≤ 0 := by
  obtain ⟨a,ha,hat⟩ := mem_closure_iff_seq_limit.mp
    (show v-testJet ⊤ l ∈ closure (↑(testJetLinear U).range : Set EnergyPair) from hv)
  choose φ hφ using ha
  let f (n : ℕ) := l+extendTest (φ n)
  let w (n : ℕ) := testJet ⊤ (f n)
  let ψ (n : ℕ) := positiveDirection l hl (φ n)
  let q (n : ℕ) := testJet U (ψ n)
  have hw : Tendsto w atTop (𝓝 v) := by
    have H (n : ℕ) : w n = testJet ⊤ l+a n := by
      change (testJetLinear ⊤) (l+extendTest (φ n)) = _
      rw [map_add,← hφ n]; rfl
    simp_rw [funext H]
    simpa only [add_sub_cancel] using hat.const_add (testJet ⊤ l)
  have grad (n : ℕ) : ‖(q n).2‖ ≤ ‖(w n).2-v.2‖ := by
    have hin : ‖(q n).2‖^2 ≤ inner ℝ (w n).2 (q n).2 := by
      rw [← real_inner_self_eq_norm_sq,MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
      apply integral_mono_ae (L2.integrable_inner (𝕜 := ℝ) _ _) (L2.integrable_inner (𝕜 := ℝ) _ _)
      filter_upwards [(gradient_memLp (ψ n)).coeFn_toLp,(gradient_memLp (f n)).coeFn_toLp] with z hq hf
      change (q n).2 z = ∇ (ψ n : ℂ → ℝ) z at hq
      change (w n).2 z = ∇ (f n : ℂ → ℝ) z at hf
      change inner ℝ ((q n).2 z) ((q n).2 z) ≤ inner ℝ ((w n).2 z) ((q n).2 z)
      rw [hq,hf,gradient_positiveDirection]
      rw [real_inner_smul_left,real_inner_smul_right]
      exact mul_le_of_le_one_left (mul_nonneg (Real.smoothTransition.nonneg _) real_inner_self_nonneg)
        (Real.smoothTransition.le_one _)
    have hsign := hsub (ψ n) (fun z => transitionPrimitive_nonneg _)
    change inner ℝ v.2 (q n).2 ≤ 0 at hsign
    have hCS := real_inner_le_norm ((w n).2-v.2) (q n).2
    rw [inner_sub_left] at hCS
    by_cases h0 : ‖(q n).2‖ = 0
    · simpa only [h0] using norm_nonneg ((w n).2-v.2)
    · apply le_of_mul_le_mul_right (b := ‖(q n).2‖) _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0))
      nlinarith
  have lim : Tendsto (fun n => ‖(q n).2‖) atTop (𝓝 0) := by
    have H := (continuous_snd.continuousAt.tendsto.comp hw).sub_const v.2
    apply squeeze_zero (fun _ => norm_nonneg _) grad
    simpa [Function.comp_def] using H.norm
  obtain ⟨C,hC,hp⟩ := poincare_dirichletSpace hB hUB
  have lim' : Tendsto (fun n => (q n).1) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun n => hp _ (testJet_mem_dirichletSpace (ψ n)))
    simpa using lim.const_mul C
  have h₀ : transitionPrimitive 0 = 0 := transitionPrimitive_zero le_rfl
  let Θ := transitionPrimitive_lipschitz.compLp (μ := (volume : Measure ℂ)) (p := 2) h₀
  have eq (n : ℕ) : Θ (w n).1 = (q n).1 := by
    apply Lp.ext
    have H {V : Opens ℂ} (g : 𝓓(V,ℝ)) : ⇑(testJet V g).1 =ᵐ[volume] g :=
      (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).coeFn_toLp
    filter_upwards [transitionPrimitive_lipschitz.coeFn_compLp h₀ (w n).1,H (f n),H (ψ n)] with z h₁ h₂ h₃
    exact (h₁.trans (congrArg transitionPrimitive h₂)).trans h₃.symm
  have hθ : Θ v.1 = 0 := tendsto_nhds_unique
    ((transitionPrimitive_lipschitz.continuous_compLp h₀).continuousAt.tendsto.comp
      (continuous_fst.continuousAt.tendsto.comp hw)) (lim'.congr (fun n => (eq n).symm))
  have ha := transitionPrimitive_lipschitz.coeFn_compLp h₀ v.1
  change ⇑(Θ v.1) =ᵐ[volume] _ at ha
  rw [hθ] at ha
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [ha,Lp.coeFn_zero ℝ 2 (volume : Measure ℂ)] with z hz h0
  change (0 : RealField) z = 0 at h0
  change v.1 z ≤ (0 : RealField) z
  change (0 : RealField) z = transitionPrimitive (v.1 z) at hz
  rw [h0] at hz ⊢
  exact le_of_not_gt (fun h => (transitionPrimitive_pos h).ne' hz.symm)

end Muskat.Proof
