module

public import Muskat.Two.WeightedTest
public import Muskat.Two.ConformalPhase
public import Muskat.Analysis.SmoothRadialDegree

@[expose] public section

/-! # Stability of the signed Jacobian under local energy approximation -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Two

theorem SquareLimit.varying_mul {μ : Measure ℂ} {f k : ℕ → ℂ → ℝ} {F K : ℂ → ℝ}
    (h : SquareLimit μ f F) (hk : ∀ n, Measurable (k n)) (hK : Measurable K)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n z, |k n z| ≤ B) (hb' : ∀ z, |K z| ≤ B)
    (ht : ∀ z, Tendsto (fun n => k n z) atTop (𝓝 (K z))) :
    SquareLimit μ (fun n z => k n z*f n z) (fun z => K z*F z) := by
  have hn (n : ℕ) := memLp_top_of_bound (μ := μ) (hk n).aestronglyMeasurable B (ae_of_all _ (hb n))
  have hN := memLp_top_of_bound (μ := μ) hK.aestronglyMeasurable B (ae_of_all _ hb')
  let u (n : ℕ) (z : ℂ) := (k n z-K z)*F z
  have hu (n : ℕ) : MemLp (u n) 2 μ := ((hn n).sub hN).fun_mul h.lim_mem
  have hc : Tendsto (fun n => ∫ z, u n z^2 ∂μ) atTop (𝓝 0) := by
    have H := tendsto_integral_filter_of_dominated_convergence (μ := μ)
      (F := fun n z => u n z^2) (f := fun _ => (0:ℝ)) (fun z => (2*B)^2*F z^2)
      (Eventually.of_forall fun n => (hu n).integrable_sq.aestronglyMeasurable) (by
        apply Eventually.of_forall
        intro n
        filter_upwards with z
        have hbs : |k n z-K z| ≤ 2*B := (abs_sub _ _).trans (by linarith [hb n z,hb' z])
        have HH := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hbs
        rw [sq_abs] at HH
        change ‖((k n z-K z)*F z)^2‖ ≤ _
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),mul_pow]
        exact mul_le_mul_of_nonneg_right HH (sq_nonneg _)) (h.lim_mem.integrable_sq.const_mul _) (ae_of_all _ fun z => by
          simpa [u] using (((ht z).sub_const (K z)).mul_const (F z)).pow 2)
    simpa only [integral_zero] using H
  refine ⟨fun n => (hn n).fun_mul (h.seq_mem n),hN.fun_mul h.lim_mem,?_⟩
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) (g := fun n =>
    2*B^2*(∫ z, (f n z-F z)^2 ∂μ) + 2*(∫ z, u n z^2 ∂μ))
  · intro n
    have i₁ := ((h.seq_mem n).sub h.lim_mem).integrable_sq
    have i₂ := (hu n).integrable_sq
    have h₁ : Integrable (fun z => (k n z*f n z-K z*F z)^2) μ :=
      (((hn n).fun_mul (h.seq_mem n)).sub (hN.fun_mul h.lim_mem)).integrable_sq
    have ia : Integrable (fun z => 2*B^2*(f n z-F z)^2) μ := i₁.const_mul _
    have ib : Integrable (fun z => 2*u n z^2) μ := i₂.const_mul _
    rw [← integral_const_mul,← integral_const_mul,← integral_add ia ib]
    apply integral_mono h₁ ((i₁.const_mul _).add (i₂.const_mul _))
    intro z
    have HB := (sq_le_sq₀ (abs_nonneg _) hB).mpr (hb n z)
    rw [sq_abs] at HB
    change (k n z*f n z-K z*F z)^2 ≤ _+_
    dsimp only [u,Pi.sub_apply]
    nlinarith only [sq_nonneg (k n z*(f n z-F z)-(k n z-K z)*F z),
      mul_le_mul_of_nonneg_right HB (sq_nonneg (f n z-F z))]
  · simpa only [mul_zero,add_zero] using (h.tendsto.const_mul (2*B^2)).add (hc.const_mul 2)

theorem weighted_jacobian_limit {μ : Measure ℂ} {U₁ U₂ V₁ V₂ k : ℕ → ℂ → ℝ}
    {u₁ u₂ v₁ v₂ K : ℂ → ℝ} (hu₁ : SquareLimit μ U₁ u₁) (hu₂ : SquareLimit μ U₂ u₂)
    (hv₁ : SquareLimit μ V₁ v₁) (hv₂ : SquareLimit μ V₂ v₂) (hk : ∀ n, Measurable (k n)) (hK : Measurable K)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n z, |k n z| ≤ B) (hb' : ∀ z, |K z| ≤ B)
    (ht : ∀ z, Tendsto (fun n => k n z) atTop (𝓝 (K z))) :
    Tendsto (fun n => ∫ z, k n z*(U₁ n z*V₂ n z-U₂ n z*V₁ n z) ∂μ) atTop
      (𝓝 (∫ z, K z*(u₁ z*v₂ z-u₂ z*v₁ z) ∂μ)) := by
  have h₁ := hu₁.varying_mul hk hK hB hb hb' ht
  have h₂ := hu₂.varying_mul hk hK hB hb hb' ht
  have use {f g : ℕ → ℂ → ℝ} {F G : ℂ → ℝ} (hf : SquareLimit μ f F) (hg : SquareLimit μ g G) :=
    local_square_pair_tendsto hf.seq_mem hg.seq_mem hf.lim_mem hg.lim_mem hf.tendsto hg.tendsto
  have H := (use h₁ hv₂).sub (use h₂ hv₁)
  have Eq {k x y s t : ℂ → ℝ} (h₁ : MemLp (fun z => k z*x z) 2 μ) (h₂ : MemLp (fun z => k z*y z) 2 μ)
      (hs : MemLp s 2 μ) (ht : MemLp t 2 μ) :
      (∫ z, k z*(x z*t z-y z*s z) ∂μ) = (∫ z, k z*x z*t z ∂μ)-(∫ z, k z*y z*s z ∂μ) := by
    have hi₁ : Integrable (fun z => k z*x z*t z) μ := h₁.integrable_mul ht
    have hi₂ : Integrable (fun z => k z*y z*s z) μ := h₂.integrable_mul hs
    rw [← integral_sub hi₁ hi₂]; apply integral_congr_ae; filter_upwards with z; ring
  rw [Eq h₁.lim_mem h₂.lim_mem hv₁.lim_mem hv₂.lim_mem]
  exact H.congr (fun n => (Eq (h₁.seq_mem n) (h₂.seq_mem n) (hv₁.seq_mem n) (hv₂.seq_mem n)).symm)

end Muskat.Two
