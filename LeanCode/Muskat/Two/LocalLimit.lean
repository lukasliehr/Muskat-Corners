module

public import Muskat.Two.LocalMollifier

@[expose] public section

/-! Reconstruction of a single representative from a sequence Cauchy in L²
on every closed disk. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology

namespace Muskat.Two

theorem toLp2_dist_sq {f g : ℂ → ℝ} {μ : Measure ℂ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g)^2 = ∫ y, (f y-g y)^2 ∂μ := by
  rw [dist_eq_norm,← MemLp.toLp_sub]
  exact toLp2_norm_sq (hf.sub hg)

theorem diskCauchy_glue {v : ℕ → ℂ → ℝ}
    (hi : ∀ n k : ℕ, MemLp (v n) 2 (volume.restrict (closedBall 0 (k+1:ℝ))))
    (hc : ∀ k : ℕ, Tendsto (fun nm : ℕ × ℕ => ∫ z in closedBall 0 (k+1:ℝ), (v nm.1 z-v nm.2 z)^2)
      atTop (𝓝 0)) :
    ∃ w : ℂ → ℝ, (∀ K : Set ℂ, IsCompact K → MemLp w 2 (volume.restrict K)) ∧
      ∀ K : Set ℂ, IsCompact K → Tendsto (fun n => ∫ z in K, (v n z-w z)^2) atTop (𝓝 0) := by
  classical
  let B (k : ℕ) := closedBall (0:ℂ) (k+1:ℝ)
  let μ (k : ℕ) := (volume : Measure ℂ).restrict (B k)
  let V (k n : ℕ) : Lp ℝ 2 (μ k) := (hi n k).toLp (v n)
  have he (k n m) : dist (V k n) (V k m)^2 = ∫ z, (v n z-v m z)^2 ∂μ k := toLp2_dist_sq .. 
  have hC (k) : CauchySeq (V k) := by
    apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
    have hc' : Tendsto (fun nm : ℕ × ℕ => ∫ z, (v nm.1 z-v nm.2 z)^2 ∂μ k) atTop (𝓝 0) := hc k
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hc'
    simpa only [← he,Function.comp_def,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hh
  choose L hL using fun k => cauchySeq_tendsto_of_complete (hC k)
  have hdist (k : ℕ) : Tendsto (fun n => ∫ z, (v n z-L k z)^2 ∂μ k) atTop (𝓝 0) := by
    have hh := ((hL k).dist (tendsto_const_nhds (x := L k))).pow 2
    rw [dist_self,zero_pow (by decide : (2:ℕ) ≠ 0)] at hh
    apply hh.congr
    intro n
    simpa only [Lp.toLp_coeFn,V] using toLp2_dist_sq (hi n k) (Lp.memLp (L k))
  have hmono {i j : ℕ} (h : i ≤ j) : μ i ≤ μ j :=
    Measure.restrict_mono (closedBall_subset_closedBall (by exact_mod_cast Nat.succ_le_succ h)) le_rfl
  have hagree {i j : ℕ} (h : i ≤ j) : (L i : ℂ → ℝ) =ᵐ[μ i] (L j : ℂ → ℝ) := by
    have hLj := (Lp.memLp (L j)).mono_measure (hmono h)
    have hloc : Tendsto (fun n => ∫ z, (v n z-L j z)^2 ∂μ i) atTop (𝓝 0) := by
      apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) (.of_forall ?_) (hdist j)
      intro n
      apply integral_mono_measure (hmono h) _ ((hi n j).sub (Lp.memLp (L j))).integrable_sq
      exact .of_forall fun _ => sq_nonneg _
    have ht : Tendsto (V i) atTop (𝓝 (hLj.toLp (L j))) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      have hh := Real.continuous_sqrt.continuousAt.tendsto.comp hloc
      have hEq (n) : (∫ z, (v n z-L j z)^2 ∂μ i) = dist (V i n) (hLj.toLp (L j))^2 :=
        (toLp2_dist_sq (hi n i) hLj).symm
      simpa only [Function.comp_def,hEq,Real.sqrt_sq dist_nonneg,Real.sqrt_zero] using hh
    rw [tendsto_nhds_unique (hL i) ht]
    exact hLj.coeFn_toLp
  have hboth : ∀ᵐ z : ℂ, ∀ i j : ℕ, z ∈ B i → z ∈ B j → L i z = L j z := by
    apply ae_all_iff.mpr
    intro i
    apply ae_all_iff.mpr
    intro j
    rcases le_total i j with h | h
    · have h₀ := (ae_restrict_iff' (s := B i) measurableSet_closedBall).mp (hagree h)
      filter_upwards [h₀] with z hz using fun hi _ => hz hi
    · have h₀ := (ae_restrict_iff' (s := B j) measurableSet_closedBall).mp (hagree h)
      filter_upwards [h₀] with z hz using fun _ hj => (hz hj).symm
  let w (z : ℂ) := L ⌈‖z‖⌉₊ z
  have hw (k : ℕ) : w =ᵐ[μ k] (L k : ℂ → ℝ) := by
    filter_upwards [ae_restrict_of_ae (s := B k) hboth,
      self_mem_ae_restrict (μ := (volume : Measure ℂ)) (s := B k) measurableSet_closedBall] with z h hz
    exact h _ _ (mem_closedBall_zero_iff.mpr (by linarith [Nat.le_ceil ‖z‖])) hz
  have hwl (k : ℕ) : MemLp w 2 (μ k) := (Lp.memLp (L k)).ae_eq (hw k).symm
  have hs {K : Set ℂ} (hK : IsCompact K) : ∃ k : ℕ, volume.restrict K ≤ μ k := by
    obtain ⟨R,_,hR⟩ := hK.isBounded.exists_pos_norm_lt
    refine ⟨⌈R⌉₊,Measure.restrict_mono ?_ le_rfl⟩
    intro z hz
    exact mem_closedBall_zero_iff.mpr (by linarith [hR z hz,Nat.le_ceil R])
  refine ⟨w,?_,?_⟩
  · intro K hK
    obtain ⟨k,hk⟩ := hs hK
    exact (hwl k).mono_measure hk
  · intro K hK
    obtain ⟨k,hk⟩ := hs hK
    have hh (n) : (∫ z, (v n z-w z)^2 ∂μ k) = ∫ z, (v n z-L k z)^2 ∂μ k := by
      apply integral_congr_ae
      filter_upwards [hw k] with z hz using congrArg (fun y : ℝ => (v n z-y)^2) hz
    apply squeeze_zero' (.of_forall fun n => integral_nonneg (fun _ => sq_nonneg _))
      (.of_forall fun n => ?_) (hdist k)
    rw [← hh]
    exact integral_mono_measure hk (.of_forall fun _ => sq_nonneg _) ((hi n k).sub (hwl k)).integrable_sq

end Muskat.Two
