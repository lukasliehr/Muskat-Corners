module

public import Muskat.One.Gradient

@[expose] public section

/-! # Local compactness of Poisson fields and their gradients -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology UniformConvergence Uniformity

namespace Muskat.Proof

/-- Local Arzelà–Ascoli on a proper normed space, in the compact-open topology. -/
theorem locally_uniform_subsequence {E F : Type*} [NormedAddCommGroup E] [ProperSpace E]
    [NormedAddCommGroup F] [ProperSpace F] {f : ℕ → E → F} (he : Equicontinuous f)
    (hb : ∀ x, ∃ M : ℝ, ∀ n, ‖f n x‖ ≤ M) :
    ∃ (g : E → F) (σ : ℕ → ℕ), StrictMono σ ∧ TendstoLocallyUniformly (f ∘ σ) g atTop := by
  let S : Set (Set E) := {K | IsCompact K}
  let seq (n : ℕ) := UniformOnFun.ofFun S (f n)
  let G := fun g : E →ᵤ[S] F => UniformOnFun.toFun S g
  letI : (𝓤 (E →ᵤ[S] F)).IsCountablyGenerated := by
    apply UniformOnFun.isCountablyGenerated_uniformity (t := fun n : ℕ => closedBall (0:E) n)
    · exact fun n => isCompact_closedBall _ _
    · exact fun _ _ hab => closedBall_subset_closedBall (by exact_mod_cast hab)
    · intro K hK
      obtain ⟨R,hR⟩ := (show IsCompact K from hK).isBounded.subset_closedBall (0:E)
      obtain ⟨n,hn⟩ := exists_nat_ge R
      exact ⟨n,hR.trans (closedBall_subset_closedBall hn)⟩
  have hcmp := ArzelaAscoli.isCompact_closure_of_isClosedEmbedding (fun K (hK : K ∈ S) => hK)
    (α := F) (s := range seq) (F := G) .id ?ec ?pc
  case ec =>
    intro K hK x hx
    apply EquicontinuousAt.equicontinuousWithinAt _ K
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ,hδ,H⟩ := Metric.equicontinuousAt_iff.mp (he x) ε hε
    refine ⟨δ,hδ,fun y hy i => ?_⟩
    obtain ⟨i,n,rfl⟩ := i
    exact H y hy n
  case pc =>
    intro K hK x hx
    obtain ⟨M,hM⟩ := hb x
    exact ⟨closedBall 0 M,isCompact_closedBall _ _, fun i ⟨n,hn⟩ => hn ▸ (mem_closedBall_zero_iff.mpr (hM n))⟩
  obtain ⟨v, _,σ,hσ,hlim⟩ := hcmp.tendsto_subseq (fun n => subset_closure (mem_range_self n))
  refine ⟨G v,σ,hσ,?_⟩
  simpa [tendstoLocallyUniformly_iff_forall_isCompact,UniformOnFun.tendsto_iff_tendstoUniformlyOn,S,seq,G,Function.comp_def] using hlim

/-- Comparison of the gradients of two fields at a center, using their boundary
values on a disk. The error term is uniform in their indicator sources. -/
theorem gradient_compare_of_replacement_errors {u v : ℂ → ℝ} (cu : Continuous u) (cv : Continuous v)
    (c : ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hb : ∀ z ∈ sphere c r, |u z - v z| ≤ ε)
    (hu : ‖fderiv ℝ u c - fderiv ℝ (poissonExtension c r u) c‖ ≤ 48*r)
    (hv : ‖fderiv ℝ v c - fderiv ℝ (poissonExtension c r v) c‖ ≤ 48*r) :
    ‖fderiv ℝ u c - fderiv ℝ v c‖ ≤ 96*r + 8*ε/r := by
  let p := poissonExtension c r u
  let q := poissonExtension c r v
  have cp : ContinuousOn p (closure (ball c r)) := closure_ball c hr.ne' ▸ continuousOn_poissonExtension hr cu.continuousOn
  have cq : ContinuousOn q (closure (ball c r)) := closure_ball c hr.ne' ▸ continuousOn_poissonExtension hr cv.continuousOn
  have hp := poissonExtension_harmonic (c := c) hr cu.continuousOn
  have hq := poissonExtension_harmonic (c := c) hr cv.continuousOn
  have bd {z : ℂ} (hz : z ∈ frontier (ball c r)) : |p z - q z| ≤ ε := by
    have H := frontier_ball_subset_sphere hz
    change |poissonExtension c r u z - poissonExtension c r v z| ≤ _
    rw [poissonExtension_eqOn u H,poissonExtension_eqOn v H]; exact hb z H
  have bd' (w : ℂ) (hw : w ∈ ball c r) : |p w-q w| ≤ ε := by
    have h₁ := boundedHarmonicComparison_of_harmonic (cp.sub cq) (hp.sub hq)
      _ isOpen_ball isBounded_ball Subset.rfl (fun _ => ε) continuousOn_const (harmonicOnNhd_const _)
      (fun z hz => (abs_le.mp (bd hz)).2) w hw
    have h₂ := boundedHarmonicComparison_of_harmonic (cq.sub cp) (hq.sub hp)
      _ isOpen_ball isBounded_ball Subset.rfl (fun _ => ε) continuousOn_const (harmonicOnNhd_const _)
      (fun z hz => by change q z - p z ≤ ε; linarith [(abs_le.mp (bd hz)).1]) w hw
    exact abs_le.mpr ⟨by change q w - p w ≤ ε at h₂; linarith, h₁⟩
  have hgrad := harmonic_gradient_bound hr hε (hp.sub hq) bd'
  have hz : c ∈ ball c r := mem_ball_self hr
  rw [fderiv_sub ((hp _ hz).1.differentiableAt (by decide)) ((hq _ hz).1.differentiableAt (by decide))] at hgrad
  have h₁ := hu
  have h₂ := hv
  rw [norm_sub_rev] at h₂
  have H := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ u c) (fderiv ℝ p c) (fderiv ℝ v c)
  have H' := norm_sub_le_norm_sub_add_norm_sub (fderiv ℝ p c) (fderiv ℝ q c) (fderiv ℝ v c)
  change ‖fderiv ℝ p c-fderiv ℝ q c‖ ≤ _ at hgrad
  change ‖fderiv ℝ u c-fderiv ℝ p c‖ ≤ _ at h₁
  change ‖fderiv ℝ q c-fderiv ℝ v c‖ ≤ _ at h₂
  linarith

theorem gradient_compare_on_disk {u v : ℂ → ℝ} {A B : Set ℂ}
    (hA : MeasurableSet A) (hB : MeasurableSet B) (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v)
    (hu : WeakLap univ u (A.indicator fun _ => 1)) (hv : WeakLap univ v (B.indicator fun _ => 1))
    (c : ℂ) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) (hb : ∀ z ∈ sphere c r, |u z - v z| ≤ ε) :
    ‖fderiv ℝ u c - fderiv ℝ v c‖ ≤ 96*r + 8*ε/r := by
  exact gradient_compare_of_replacement_errors cu.continuous cv.continuous c hr hε hb
    (poisson_gradient_error hA cu hu c hr) (poisson_gradient_error hB cv hv c hr)

/-- Locally uniform convergence of `C¹` fields with indicator Laplacians is
already locally uniform convergence of their first derivatives. -/
theorem gradients_of_local_uniform {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ} {A : ℕ → Set ℂ}
    (hA : ∀ n, MeasurableSet (A n)) (hc : ∀ n, ContDiff ℝ 1 (u n))
    (hu : ∀ n, WeakLap univ (u n) ((A n).indicator fun _ => 1)) (hlim : TendstoLocallyUniformly u v atTop) :
    ContDiff ℝ 1 v ∧ TendstoLocallyUniformly (fun n => fderiv ℝ (u n)) (fderiv ℝ v) atTop := by
  let D (n : ℕ) := fderiv ℝ (u n)
  have main (K : Set ℂ) (hK : IsCompact K) : UniformCauchySeqOn D atTop K := by
    apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    let r := ε/384
    let δ := ε*r/32
    have hr : 0 < r := by dsimp [r]; positivity
    have hδ : 0 < δ := by dsimp [δ]; positivity
    obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    have hl := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim _ (isCompact_closedBall (0:ℂ) (R+r))).uniformCauchySeqOn
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp hl δ hδ
    refine ⟨N,fun m hm n hn x hx => ?_⟩
    have H := gradient_compare_on_disk (hA m) (hA n) (hc m) (hc n) (hu m) (hu n) x hr hδ (fun w hw => by
      have H' := dist_triangle w x 0
      rw [mem_sphere.mp hw] at H'
      have hw' : w ∈ closedBall 0 (R+r) := mem_closedBall.mpr (by linarith [mem_closedBall.mp (hR hx)])
      exact (hN m hm n hn w hw').le)
    rw [dist_eq_norm]
    apply H.trans_lt
    have he : 8*δ/r = ε/4 := by dsimp [δ]; field_simp; ring
    rw [he]
    dsimp [r]; linarith
  have hpt (z : ℂ) : ∃ U, Tendsto (fun n => D n z) atTop (𝓝 U) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp (main {z} (isCompact_singleton)) ε hε
    exact ⟨N,fun m hm n hn => hN m hm n hn z rfl⟩
  choose U hU using hpt
  have hD : TendstoLocallyUniformly D U atTop := tendstoLocallyUniformly_iff_forall_isCompact.mpr
    (fun K hK => (main K hK).tendstoUniformlyOn_of_tendsto (fun x _ => hU x))
  have Hd (z : ℂ) : HasFDerivAt v (U z) z := hasFDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ
    (tendstoLocallyUniformlyOn_univ.mpr hD) (fun n x _ => ((hc n).differentiable (by decide) x).hasFDerivAt)
    (fun x _ => (tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (mem_univ x)) (mem_univ z)
  have he : fderiv ℝ v = U := funext (fun z => (Hd z).fderiv)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun z => (Hd z).differentiableAt,?_⟩,he ▸ hD⟩
  rw [he]
  exact hD.continuous (Frequently.of_forall (fun n => (hc n).continuous_fderiv (by decide)))

end Muskat.Proof
