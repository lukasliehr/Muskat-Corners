module

public import Muskat.One.EnergyStability
public import Muskat.Analysis.SmoothClip

@[expose] public section

/-! # The uniform height bounds for the pinned minimizer

A smooth contraction fixes the whole interval of allowed boundary values.
Applied to smooth competitors it decreases both terms of the relaxed energy.
The strict convexity estimate then forces the minimizing limit to be fixed.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff Gradient
namespace Muskat.Proof

def extendTest {U : Opens ℂ} (φ : 𝓓(U,ℝ)) : 𝓓((⊤ : Opens ℂ),ℝ) :=
  ⟨φ,φ.contDiff,φ.hasCompactSupport,subset_univ _⟩

def composeTest (s : ℝ) (hs : 0 ≤ s) (φ : 𝓓((⊤ : Opens ℂ),ℝ)) : 𝓓((⊤ : Opens ℂ),ℝ) :=
  ⟨smoothClip s ∘ φ,(smoothClip_contDiff s).comp φ.contDiff,
    φ.hasCompactSupport.comp_left ((smoothClip_fixed hs 0).mpr ⟨le_rfl,hs⟩),subset_univ _⟩

theorem contract_energy {b : RealField} (hb : 0 ≤ b) {s : ℝ} (hs : 0 ≤ s) (φ : 𝓓((⊤ : Opens ℂ),ℝ)) :
    relaxedObstacleEnergy b (testJet ⊤ (composeTest s hs φ)) ≤ relaxedObstacleEnergy b (testJet ⊤ φ) := by
  let ψ := composeTest s hs φ
  have gradBound : ‖(testJet ⊤ ψ).2‖ ≤ ‖(testJet ⊤ φ).2‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(gradient_memLp ψ).coeFn_toLp,(gradient_memLp φ).coeFn_toLp] with z hψ hφ
    change (testJet ⊤ ψ).2 z = ∇ (ψ : ℂ → ℝ) z at hψ
    change (testJet ⊤ φ).2 z = ∇ (φ : ℂ → ℝ) z at hφ
    change ‖(testJet ⊤ ψ).2 z‖ ≤ ‖(testJet ⊤ φ).2 z‖
    rw [hψ,hφ]
    simp only [gradient,LinearIsometryEquiv.norm_map]
    change ‖fderiv ℝ (smoothClip s ∘ φ) z‖ ≤ _
    rw [fderiv_comp _ ((smoothClip_contDiff s).differentiable (by simp) _) (φ.contDiff.differentiable (by simp) _)]
    apply ContinuousLinearMap.opNorm_comp_le .. |>.trans
    have H := norm_fderiv_le_of_lipschitz (x₀ := φ z) ℝ (smoothClip_lipschitz hs)
    exact mul_le_of_le_one_left (norm_nonneg _) H
  have val (g : 𝓓((⊤ : Opens ℂ),ℝ)) := (g.continuous.memLp_of_hasCompactSupport (p := 2) (μ := (volume : Measure ℂ))
    g.hasCompactSupport).coeFn_toLp
  have hn : Lp.posPart (testJet ⊤ ψ).1 ≤ Lp.posPart (testJet ⊤ φ).1 := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_posPart (testJet ⊤ ψ).1,Lp.coeFn_posPart (testJet ⊤ φ).1,val ψ,val φ]
      with z h₁ h₂ h₃ h₄
    change (testJet ⊤ ψ).1 z = ψ z at h₃
    change (testJet ⊤ φ).1 z = φ z at h₄
    exact (h₁.trans (congrArg (max · 0) h₃)) ▸ (h₂.trans (congrArg (max · 0) h₄)) ▸ smoothClip_posPart_le hs (φ z)
  unfold relaxedObstacleEnergy
  exact add_le_add (by nlinarith [sq_le_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mpr gradBound])
    (lp_inner_mono hb hn)

theorem clipped_mem {U : Opens ℂ} {s : ℝ} (hs : 0 ≤ s) (l : 𝓓((⊤ : Opens ℂ),ℝ))
    (hl : ∀ z, l z ∈ Icc 0 s) (φ : 𝓓(U,ℝ)) :
    testJet ⊤ (composeTest s hs (l+extendTest φ)) ∈ affineEnergy U (testJet ⊤ l) := by
  let ψ := composeTest s hs (l+extendTest φ)-l
  have hsup : tsupport (ψ : ℂ → ℝ) ⊆ tsupport (φ : ℂ → ℝ) := by
    apply closure_minimal _ (isClosed_tsupport _)
    intro z hz
    by_contra hn
    have hφ := image_eq_zero_of_notMem_tsupport hn
    apply hz
    change smoothClip s (l z + φ z)-l z = 0
    rw [hφ,add_zero,(smoothClip_fixed hs _).mpr (hl z),sub_self]
  let q : 𝓓(U,ℝ) := ⟨ψ,ψ.contDiff,ψ.hasCompactSupport,hsup.trans φ.tsupport_subset⟩
  have H := testJet_mem_dirichletSpace q
  change testJet ⊤ ψ ∈ dirichletSpace U at H
  change (testJetLinear ⊤) (composeTest s hs (l+extendTest φ)) - (testJetLinear ⊤) l ∈ dirichletSpace U
  rw [← map_sub]; exact H

theorem relaxed_minimizer_bounds {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B) (hUB : ↑U ⊆ B)
    {s : ℝ} (hs : 0 ≤ s) (l : 𝓓((⊤ : Opens ℂ),ℝ)) (hl : ∀ z, l z ∈ Icc 0 s) {v : EnergyPair} {b : RealField}
    (hb : 0 ≤ b) (hv : v ∈ affineEnergy U (testJet ⊤ l))
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U (testJet ⊤ l)) v) :
    ∀ᵐ z ∂(volume : Measure ℂ), v.1 z ∈ Icc 0 s := by
  obtain ⟨a,ha,hat⟩ := mem_closure_iff_seq_limit.mp
    (show v-testJet ⊤ l ∈ closure (↑(testJetLinear U).range : Set EnergyPair) from hv)
  choose φ hφ using ha
  let f (n : ℕ) := l+extendTest (φ n)
  let w (n : ℕ) := testJet ⊤ (f n)
  let q (n : ℕ) := testJet ⊤ (composeTest s hs (f n))
  have hw : Tendsto w atTop (𝓝 v) := by
    have He : ∀ n, w n = testJet ⊤ l + a n := fun n => by
      change (testJetLinear ⊤) (l + extendTest (φ n)) = _
      rw [map_add,← hφ n]; rfl
    simp_rw [funext He]
    simpa only [add_sub_cancel] using hat.const_add (testJet ⊤ l)
  have he := (relaxedObstacleEnergy_continuous b).continuousAt.tendsto.comp hw
  have hq (n : ℕ) : q n ∈ affineEnergy U (testJet ⊤ l) := clipped_mem hs l hl (φ n)
  have hq' := minimizing_sequence_tendsto hB hUB hb hv hmin hq
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun n => isMinOn_iff.mp hmin _ (hq n)) (fun n => contract_energy hb hs (f n)))
  have h0 := (smoothClip_fixed hs 0).mpr ⟨le_rfl,hs⟩
  let Θ := (smoothClip_lipschitz hs).compLp (μ := (volume : Measure ℂ)) (p := 2) h0
  have eq (n : ℕ) : Θ (w n).1 = (q n).1 := by
    apply Lp.ext
    let c := composeTest s hs (f n)
    have H (g : 𝓓((⊤ : Opens ℂ),ℝ)) : ⇑(testJet ⊤ g).1 =ᵐ[volume] g := (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).coeFn_toLp
    filter_upwards [(smoothClip_lipschitz hs).coeFn_compLp h0 (w n).1,H (f n),H c] with z h₁ h₂ h₃
    exact (h₁.trans (congrArg (smoothClip s) h₂)).trans h₃.symm
  have hh : Θ v.1 = v.1 := tendsto_nhds_unique
    (((smoothClip_lipschitz hs).continuous_compLp h0).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hw))
    ((continuous_fst.continuousAt.tendsto.comp hq').congr (fun n => (eq n).symm))
  have ha := (smoothClip_lipschitz hs).coeFn_compLp h0 v.1
  change ⇑(Θ v.1) =ᵐ[volume] _ at ha
  rw [hh] at ha
  exact ha.mono (fun z hz => (smoothClip_fixed hs _).mp hz.symm)

end Muskat.Proof
