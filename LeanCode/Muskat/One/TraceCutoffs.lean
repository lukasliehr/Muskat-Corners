module

public import Muskat.One.TraceCommutator

@[expose] public section

/-! # The two fixed cutoffs on the pressure-coordinate diameter -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof

def traceCutoff (a : ℝ) (ha : 0 < a) : ContDiffBump (0:ℝ) :=
  ⟨2*a,3*a,by positivity,by linarith⟩

def outerTraceCutoff (a : ℝ) (ha : 0 < a) : ContDiffBump (0:ℝ) :=
  ⟨7*a/2,4*a,by positivity,by linarith⟩

def coreCutoff (a : ℝ) (ha : 0 < a) : ContDiffBump (0:ℝ) :=
  ⟨a/2,a,half_pos ha,half_lt_self ha⟩

theorem traceCutoff_one {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : |u| ≤ 2*a) : traceCutoff a ha u = 1 :=
  (traceCutoff a ha).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu)

theorem traceCutoff_zero {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 3*a ≤ |u|) : traceCutoff a ha u = 0 :=
  (traceCutoff a ha).zero_of_le_dist (by change 3*a ≤ dist u 0; simpa only [Real.dist_eq,sub_zero] using hu)

theorem outerTraceCutoff_one {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : |u| ≤ 7*a/2) : outerTraceCutoff a ha u = 1 :=
  (outerTraceCutoff a ha).one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hu)

theorem outerTraceCutoff_zero {a : ℝ} (ha : 0 < a) {u : ℝ} (hu : 4*a ≤ |u|) : outerTraceCutoff a ha u = 0 :=
  (outerTraceCutoff a ha).zero_of_le_dist (by change 4*a ≤ dist u 0; simpa only [Real.dist_eq,sub_zero] using hu)

/-- Fixed constants for the commutator on the support of the outer trace. -/
theorem traceCutoff_commutator {a : ℝ} (ha : 0 < a) :
    let χ : ℝ → ℝ := traceCutoff a ha
    ∃ A ≥ 0, ∃ B ≥ 0, ∀ {s : ℝ}, 0 ≤ s → ∀ {f : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L f →
      Function.support f ⊆ closedBall 0 (4*a) → 0 ∉ tsupport f → (∀ u, f u ∈ Icc 0 s) →
      tracePairing (χ*f) (fun u => (χ*f) u/u^2) ≤
        tracePairing f (fun u => χ u*((χ*f) u/u^2)) + A*s*traceMoment (χ*f) + B*s^2 := by
  intro χ
  let η := coreCutoff a ha
  let k (u : ℝ) := χ u * (1-η u)
  have hc : HasCompactSupport k := (traceCutoff a ha).hasCompactSupport.mul_right
  have hχs : ContDiff ℝ 1 χ := (traceCutoff a ha).contDiff
  have hs : ContDiff ℝ 1 k := hχs.mul (contDiff_const.sub η.contDiff)
  obtain ⟨L,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hc hs (by decide)
  have h₀ : 0 ∉ tsupport k := notMem_tsupport_iff_eventuallyEq.mpr (by
    filter_upwards [ball_mem_nhds (0:ℝ) (half_pos ha)] with u hu
    have H := η.one_of_mem_closedBall (ball_subset_closedBall hu)
    simp [k,H])
  let k₁ (u : ℝ) := k u/u
  have hk₁c : HasCompactSupport k₁ := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset k)
  obtain ⟨L₁,hk₁⟩ := lipschitz_div_id hk hc h₀
  obtain ⟨L₂,hk₂⟩ := lipschitz_div_id hk₁ hk₁c (fun hz => h₀ (tsupport_div_id_subset k hz))
  have hk₂c : HasCompactSupport (fun u => k₁ u/u) := hk₁c.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset k₁)
  obtain ⟨Lχ,hχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (traceCutoff a ha).hasCompactSupport hχs (by decide)
  apply weighted_trace_commutator hχ hk₂ (traceCutoff a ha).hasCompactSupport hk₂c ha
    (fun u => ⟨(traceCutoff a ha).nonneg,(traceCutoff a ha).le_one⟩)
    (fun u hu => traceCutoff_one ha hu.le) _ _ (isCompact_closedBall _ _)
  · intro u
    have he : χ u/u^2-k₁ u/u = (χ u/u^2)*η u := by dsimp [k₁,k]; ring
    rw [he,abs_of_nonneg (mul_nonneg (div_nonneg (traceCutoff a ha).nonneg (sq_nonneg _)) η.nonneg)]
    exact mul_le_of_le_one_right (div_nonneg (traceCutoff a ha).nonneg (sq_nonneg _)) η.le_one
  · intro u hu
    have hz : η u = 0 := η.zero_of_le_dist (by change a ≤ dist u 0; simpa only [Real.dist_eq,sub_zero] using hu)
    dsimp [k₁,k]
    rw [hz]; ring

end Muskat.Proof
