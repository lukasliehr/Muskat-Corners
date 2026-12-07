module

public import Muskat.One.TraceCutoffs
public import Muskat.Analysis.HalfDiskBarrier

@[expose] public section

/-! # The incoming normal flux and the weighted Poisson boundary form -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

/-- Pair the half-disk upper estimate with a nonnegative test. The inward
normal derivative is taken with the positive depth variable in the lower
half-plane. The slope bound can depend on the fixed pin. -/
theorem weak_normal_matching {w : ℂ → ℝ} {f q N : ℝ → ℝ} {K L : ℝ≥0}
    (cw : Continuous w) (hf : LipschitzWith K f) (hfc : HasCompactSupport f)
    (hq : LipschitzWith L q) (hqc : HasCompactSupport q) (hn : ∀ u, 0 ≤ q u)
    {A : ℝ} (upper : ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ u ∈ Function.support q,
      w ⟨u,-y⟩ ≤ halfPoisson f ⟨u,-y⟩ + A*y)
    (slope : ∃ M ≥ 0, ∀ᶠ y in 𝓝[>] (0:ℝ), ∀ u ∈ Function.support q, |(w ⟨u,-y⟩-f u)/y| ≤ M)
    (limit : ∀ᵐ u ∂(volume : Measure ℝ), u ∈ Function.support q →
      Tendsto (fun y : ℝ => (w ⟨u,-y⟩-f u)/y) (𝓝[>] 0) (𝓝 (N u))) :
    (∫ u, N u*q u) + tracePairing f q ≤ A*(∫ u, q u) := by
  let V (y u : ℝ) := (w ⟨u,-y⟩-f u)/y * q u
  let P (y u : ℝ) := (f u-halfPoisson f ⟨u,-y⟩)/y * q u
  obtain ⟨B,hB⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have I := halfPoisson_continuous hf.continuous hB
  have hslice (y : ℝ) : Continuous (fun u : ℝ => (⟨u,-y⟩ : ℂ)) :=
    by rw [show (fun u : ℝ => (⟨u,-y⟩ : ℂ)) = fun u : ℝ => (u:ℂ)-(y:ℂ)*Complex.I by funext u; apply Complex.ext <;> simp]; fun_prop
  have hcV (y : ℝ) : Continuous (V y) := (((cw.comp (hslice y)).sub hf.continuous).div_const y).mul hq.continuous
  have hcP (y : ℝ) : Continuous (P y) := ((hf.continuous.sub (I.comp (hslice y))).div_const y).mul hq.continuous
  have iq := hq.continuous.integrable_of_hasCompactSupport (μ := (volume : Measure ℝ)) hqc
  obtain ⟨M,hM,hslope⟩ := slope
  have hlim : Tendsto (fun y : ℝ => ∫ u, V y u) (𝓝[>] 0) (𝓝 (∫ u, N u*q u)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => M*|q u|)
      (Eventually.of_forall fun y => (hcV y).aestronglyMeasurable) ?_ (iq.abs.const_mul M) ?_
    · filter_upwards [hslope] with y hy
      filter_upwards with u
      by_cases h : q u = 0
      · simp [V,h]
      · rw [Real.norm_eq_abs,show |V y u| = |(w ⟨u,-y⟩-f u)/y| * |q u| from abs_mul ..]
        exact mul_le_mul_of_nonneg_right (hy u h) (abs_nonneg _)
    · filter_upwards [limit] with u hu
      by_cases h : q u = 0
      · simp [V,h]
      · exact (hu h).mul_const (q u)
  have hpoisson : Tendsto (fun y : ℝ => ∫ u, P y u) (𝓝[>] 0) (𝓝 (tracePairing f q)) :=
    poisson_normal_pair hf hq hfc hqc
  apply le_of_tendsto (hlim.add hpoisson)
  filter_upwards [upper,self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy hy₀
  change (∫ u, V y u) + (∫ u, P y u) ≤ _
  rw [← integral_add ((hcV y).integrable_of_hasCompactSupport hqc.mul_left)
    ((hcP y).integrable_of_hasCompactSupport hqc.mul_left),← integral_const_mul]
  apply integral_mono (((hcV y).add (hcP y)).integrable_of_hasCompactSupport (hqc.mul_left.add hqc.mul_left)) (iq.const_mul A)
  intro u
  by_cases h : q u = 0
  · simp [V,P,h]
  · change (w ⟨u,-y⟩-f u)/y*q u + (f u-halfPoisson f ⟨u,-y⟩)/y*q u ≤ A*q u
    rw [← add_mul,← add_div]
    apply mul_le_mul_of_nonneg_right _ (hn _)
    apply (div_le_iff₀ (show 0<y from hy₀)).mpr
    linarith [hy u h]

/-- The nonnegative part of the weighted identity may be dropped once
the flux has been bounded by half-disk comparison. -/
theorem fixed_cutoff_flux_bound {a : ℝ} (ha : 0 < a) :
    let χ : ℝ → ℝ := traceCutoff a ha
    ∃ B ≥ 0, ∃ D ≥ 0, ∀ {s C E : ℝ}, 0 ≤ s →
      ∀ {f : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L f → Function.support f ⊆ closedBall 0 (4*a) →
      0 ∉ tsupport f → (∀ u, f u ∈ Icc 0 s) →
      E + tracePairing f (fun u => χ u*((χ*f) u/u^2)) ≤ C*s*traceMoment (χ*f) →
      E ≤ (C+B)*s*traceMoment (χ*f) + D*s^2 + traceMoment (χ*f)^2/(2*π) := by
  intro χ
  obtain ⟨B,hB,D,hD,H⟩ := traceCutoff_commutator ha
  refine ⟨B,hB,D,hD,?_⟩
  intro s C E hs f L hf hfK hf₀ hF hmatch
  have H' := H hs hf hfK hf₀ hF
  let g := χ*f
  have hc : HasCompactSupport f := (isCompact_closedBall (0:ℝ) (4*a)).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal hfK isClosed_closedBall)
  obtain ⟨k,hk⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (traceCutoff a ha).hasCompactSupport
    ((traceCutoff a ha).contDiff (n := 1)) (by decide)
  obtain ⟨k',hg⟩ := lipschitz_mul_of_compact hk hf (traceCutoff a ha).hasCompactSupport hc
  have hgc : HasCompactSupport g := hc.mul_left
  have h₀ : 0 ∉ tsupport g := fun hz => hf₀ (tsupport_mul_subset_right (f := χ) (g := f) hz)
  have hId := weighted_trace_identity hg hgc h₀
  have hnon : 0 ≤ tracePairing (fun u => g u/u) (fun u => g u/u) := by
    unfold tracePairing
    refine div_nonneg (integral_nonneg (fun z => ?_)) (by positivity)
    exact div_nonneg (mul_self_nonneg _) (sq_nonneg _)
  change tracePairing g (fun u => g u/u^2) ≤ tracePairing f (fun u => χ u*(g u/u^2))+B*s*traceMoment g+D*s^2 at H'
  change E+tracePairing f (fun u => χ u*(g u/u^2)) ≤ C*s*traceMoment g at hmatch
  change E ≤ (C+B)*s*traceMoment g+D*s^2+traceMoment g^2/(2*π)
  change tracePairing g (fun u => g u/u^2) = tracePairing (fun u => g u/u) (fun u => g u/u)-traceMoment g^2/(2*π) at hId
  nlinarith only [H',hmatch,hId,hnon]

end Muskat.Proof
