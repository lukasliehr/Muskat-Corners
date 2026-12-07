module

public import Muskat.Two.WeakCompactness

@[expose] public section

/-! Reconstruction of local weak L² limits of planar vector fields, with a
single subsequence and representative valid on every bounded set. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

theorem lp_vec_inner {μ : Measure ℂ} {f g : ℂ → ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ z, inner ℝ (f z) (g z) ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z h h' using congrArg₂ (inner ℝ) h h'

theorem lp_vec_norm_sq {μ : Measure ℂ} {f : ℂ → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ z, ‖f z‖^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,lp_vec_inner]; simp only [real_inner_self_eq_norm_sq]

theorem integral_inner_indicator {S T : Set ℂ} (hT : MeasurableSet T) (hsub : T ⊆ S)
    (f g : ℂ → ℂ) :
    (∫ z in S, inner ℝ (f z) (T.indicator g z)) = ∫ z in T, inner ℝ (f z) (g z) := by
  have he (z) : inner ℝ (f z) (T.indicator g z) = T.indicator (fun z => inner ℝ (f z) (g z)) z := by
    by_cases hz : z ∈ T <;> simp [hz]
  simp only [he,integral_indicator hT,Measure.restrict_restrict hT,inter_eq_left.mpr hsub]

/-- Sequence converging weakly on every compact set, for the actual vector
fields and locally L² test functions on the plane. -/
def WeakLocally (f : ℕ → ℂ → ℂ) (v : ℂ → ℂ) : Prop :=
  ∀ K : Set ℂ, IsCompact K → MemLp v 2 (volume.restrict K) ∧
    ∀ g : ℂ → ℂ, MemLp g 2 (volume.restrict K) →
      Tendsto (fun n => ∫ z in K, inner ℝ (f n z) (g z)) atTop (𝓝 (∫ z in K, inner ℝ (v z) (g z)))

theorem weakL2subseq {f : ℕ → ℂ → ℂ} (hf : ∀ n K, IsCompact K → MemLp (f n) 2 (volume.restrict K))
    (hbound : ∀ K, IsCompact K → ∃ C : ℝ, ∀ n, (∫ z in K, ‖f n z‖^2) ≤ C) :
    ∃ (s : ℕ → ℕ) (v : ℂ → ℂ), StrictMono s ∧ WeakLocally (f ∘ s) v := by
  let B (i : ℕ) := closedBall (0:ℂ) (i+1:ℝ)
  let μ (i : ℕ) := (volume : Measure ℂ).restrict (B i)
  have hcB (i) : IsCompact (B i) := isCompact_closedBall _ _
  let F (i n : ℕ) : Lp ℂ 2 (μ i) := (hf n _ (hcB i)).toLp (f n)
  choose C hC using fun i => hbound _ (hcB i)
  have hnorm (i n : ℕ) : ‖F i n‖ ≤ Real.sqrt (C i) := by
    have hh := Real.sqrt_le_sqrt (hC i n)
    rw [← lp_vec_norm_sq (hf n _ (hcB i)),Real.sqrt_sq (norm_nonneg _)] at hh
    exact hh
  obtain ⟨s,v,hs,hv⟩ := weakHilbertFamily (E := fun i => Lp ℂ 2 (μ i)) F (fun i => Real.sqrt (C i)) hnorm
  have hw (i) (g : ℂ → ℂ) (hg : MemLp g 2 (μ i)) :
      Tendsto (fun n => ∫ z in B i, inner ℝ (f (s n) z) (g z)) atTop
      (𝓝 (∫ z in B i, inner ℝ (v i z) (g z))) := by
    have hh := (hv i).2 (hg.toLp g)
    have hlim := lp_vec_inner (Lp.memLp (v i)) hg
    rw [Lp.toLp_coeFn] at hlim
    simpa only [Function.comp_apply,F,lp_vec_inner,hlim] using hh
  have hlocal {K : Set ℂ} (hK : IsCompact K) {i : ℕ} (hKi : K ⊆ B i)
      (g : ℂ → ℂ) (hg : MemLp g 2 (volume.restrict K)) :
      Tendsto (fun n => ∫ z in K, inner ℝ (f (s n) z) (g z)) atTop
        (𝓝 (∫ z in K, inner ℝ (v i z) (g z))) := by
    have hgi : MemLp (K.indicator g) 2 (μ i) := by
      apply (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).mpr
      dsimp only [μ]; rwa [Measure.restrict_restrict hK.measurableSet,inter_eq_left.mpr hKi]
    simpa only [integral_inner_indicator hK.measurableSet hKi] using hw i _ hgi
  have hagree {i j : ℕ} (hij : i ≤ j) : (v i : ℂ → ℂ) =ᵐ[μ i] (v j : ℂ → ℂ) := by
    have hS : B i ⊆ B j := closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ hij)
    have hmem := (Lp.memLp (v j)).mono_measure (Measure.restrict_mono hS le_rfl)
    let A : Lp ℂ 2 (μ i) := hmem.toLp (v j)
    have he : v i = A := by
      apply ext_inner_right ℝ
      intro g
      have hh := tendsto_nhds_unique (hw i g (Lp.memLp g)) (hlocal (hcB i) hS g (Lp.memLp g))
      have h₁ := lp_vec_inner (Lp.memLp (v i)) (Lp.memLp g)
      have h₂ := lp_vec_inner hmem (Lp.memLp g)
      simpa only [Lp.toLp_coeFn] using h₁.trans (hh.trans h₂.symm)
    rw [he]; exact hmem.coeFn_toLp
  have hboth : ∀ᵐ z : ℂ, ∀ i j : ℕ, z ∈ B i → z ∈ B j → v i z = v j z := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    rcases le_total i j with h | h
    · have h₀ := (ae_restrict_iff' (s := B i) measurableSet_closedBall).mp (hagree h)
      filter_upwards [h₀] with z hz using fun hi _ => hz hi
    · have h₀ := (ae_restrict_iff' (s := B j) measurableSet_closedBall).mp (hagree h)
      filter_upwards [h₀] with z hz using fun _ hj => (hz hj).symm
  let w (z : ℂ) := v ⌈‖z‖⌉₊ z
  refine ⟨s,w,hs,?_⟩
  intro K hK
  obtain ⟨R,_,hR⟩ := hK.isBounded.exists_pos_norm_lt
  let i := ⌈R⌉₊
  have hKi : K ⊆ B i := fun z hz => mem_closedBall_zero_iff.mpr (by dsimp [i]; linarith [hR z hz,Nat.le_ceil R])
  have he : w =ᵐ[volume.restrict K] (v i : ℂ → ℂ) := by
    filter_upwards [ae_restrict_of_ae (s := K) hboth,self_mem_ae_restrict (μ := (volume : Measure ℂ)) hK.measurableSet]
      with z hh hz
    exact hh _ _ (mem_closedBall_zero_iff.mpr (by linarith [Nat.le_ceil ‖z‖])) (hKi hz)
  refine ⟨((Lp.memLp (v i)).mono_measure (Measure.restrict_mono hKi le_rfl)).ae_eq he.symm,?_⟩
  intro g hg
  rw [integral_congr_ae (f := fun z => inner ℝ (w z) (g z)) (g := fun z => inner ℝ (v i z) (g z))
    (he.mono fun z hz => congrArg (inner ℝ · (g z)) hz)]
  exact hlocal hK hKi _ hg

end Muskat.Two
