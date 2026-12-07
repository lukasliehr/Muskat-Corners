module

public import Muskat.Two.ScaleDrift

@[expose] public section

/-! Annular truncations of the unrenormalized, centered drift. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Muskat.Two

/-- Truncating at both radii makes the complex inverse square integrable. -/
def annularKernel (r R : ℝ) (ζ : ℂ) : ℂ := if ‖ζ‖ ∈ Ioc r R then (ζ^2)⁻¹ else 0

theorem integrable_annularKernel {r R : ℝ} (hr : 0 < r) : Integrable (annularKernel r R) := by
  let K := Metric.closedBall (0 : ℂ) R
  apply (integrableOn_iff_integrable_of_support_subset (s := K) ?_).mp
  · have hK : IsCompact K := isCompact_closedBall _ _
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    apply (integrable_const (r^2)⁻¹).mono'
    · apply Measurable.aestronglyMeasurable
      exact Measurable.ite (measurable_norm measurableSet_Ioc) (by fun_prop) measurable_const
    · filter_upwards with ζ
      unfold annularKernel
      split_ifs with h
      · rw [norm_inv,norm_pow]
        gcongr; exact h.1.le
      · simp; positivity
  · intro ζ hζ
    by_contra hn
    have hh : R < ‖ζ‖ := by simpa [K] using hn
    exact hζ (if_neg (fun h => hh.not_ge h.2))

theorem annularKernel_integral_zero (r R : ℝ) : ∫ ζ, annularKernel r R ζ = 0 := by
  let p : Circle := ⟨Complex.I,by change dist Complex.I 0 = 1; simp⟩
  let e := rotation p
  have he (ζ : ℂ) : annularKernel r R (e ζ) = -annularKernel r R ζ := by
    change annularKernel r R (Complex.I*ζ) = _
    by_cases h : ‖ζ‖ ∈ Ioc r R <;> simp [annularKernel,mul_pow,h]
  have hi := e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding (annularKernel r R)
  simp_rw [he] at hi
  rw [integral_neg] at hi
  linear_combination -(1/2 : ℂ)*hi

/-- The subtracted flat half-plane contributes zero on every centered annulus.
Negation interchanges the half-planes and preserves the inverse square.
Quarter rotation changes the sign of the kernel on the full annulus. -/
theorem annularKernel_flatIntegral {r R : ℝ} (hr : 0 < r) :
    ∫ ζ in below (fun _ => 0), annularKernel r R ζ = 0 := by
  let D := below fun _ => 0
  have hm : MeasurableSet D := (Proof.isOpen_below continuous_const).measurableSet
  have hnull : ∀ᵐ ζ : ℂ, ζ.im ≠ 0 := by
    simpa [ae_iff] using Proof.volume_graph_zero (g := fun _ => 0) measurable_const
  have hswap : (fun ζ : ℂ => D.indicator (annularKernel r R) (-ζ)) =ᵐ[volume]
      Dᶜ.indicator (annularKernel r R) := by
    filter_upwards [hnull] with ζ hζ
    rcases lt_or_gt_of_ne hζ with h | h <;> simp [D,below,Set.indicator,annularKernel,h, h.not_gt]
  have hsame : (∫ ζ in Dᶜ, annularKernel r R ζ) = ∫ ζ in D, annularKernel r R ζ := by
    rw [← integral_indicator hm.compl,← integral_congr_ae hswap,integral_neg_eq_self,integral_indicator hm]
  have hh := integral_add_compl hm (integrable_annularKernel (R := R) hr)
  rw [hsame,annularKernel_integral_zero] at hh
  linear_combination (1/2 : ℂ)*hh

/-- The affine field is the limit over annuli of the raw lower-phase integral.
The center is arbitrary and can be on either side of the graph. -/
theorem centeredDrift_annularLimit {g : ℝ → ℝ} {H r : ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (hr : 0 < r) (c : ℝ) (z : ℂ) :
    Tendsto (fun n : ℕ => (c:ℂ) * ∫ ζ in below (fun x => g (z.re+x)-z.im), annularKernel r n ζ)
      atTop (𝓝 (centeredDrift c g z r)) := by
  let G (x : ℝ) := g (z.re+x)-z.im
  let D := below G
  let D₀ := below fun _ => 0
  have hc : Continuous G := (hg.comp (continuous_const.add continuous_id)).sub continuous_const
  have hD : MeasurableSet D := (Proof.isOpen_below hc).measurableSet
  have hD₀ : MeasurableSet D₀ := (Proof.isOpen_below continuous_const).measurableSet
  have hb (x : ℝ) : |G x| ≤ H+|z.im| := (abs_sub ..).trans (add_le_add_left (hH _) _)
  have hi := integrable_scaleDensity hc hb hr
  have heq (R : ℝ) : (∫ ζ in D, annularKernel r R ζ) =
      ∫ ζ, (Metric.closedBall (0:ℂ) R).indicator (scaleDensity G r) ζ := by
    have ha := integrable_annularKernel (R := R) hr
    calc
      _ = (∫ ζ in D, annularKernel r R ζ) - ∫ ζ in D₀, annularKernel r R ζ := by
        rw [show (∫ ζ in D₀, annularKernel r R ζ) = 0 from annularKernel_flatIntegral hr,sub_zero]
      _ = _ := by
        rw [← integral_indicator hD,← integral_indicator hD₀,
          ← integral_sub (ha.indicator hD) (ha.indicator hD₀)]
        congr 1
        funext ζ
        dsimp only [D,D₀]
        by_cases hζ : ζ ∈ below G <;> by_cases h₀ : ζ ∈ below (fun _ => 0) <;>
          by_cases hl : r < ‖ζ‖ <;> by_cases hu : ‖ζ‖ ≤ R <;>
          simp [annularKernel,scaleDensity,stripSource,Set.indicator,hζ,h₀,hl,hu,div_eq_mul_inv]
  apply Tendsto.const_mul
  change Tendsto (fun n : ℕ => ∫ ζ in D, annularKernel r n ζ) atTop (𝓝 (∫ ζ, scaleDensity G r ζ))
  simp_rw [heq]
  apply tendsto_integral_of_dominated_convergence (fun ζ => ‖scaleDensity G r ζ‖)
    (fun n => (hi.indicator measurableSet_closedBall).aestronglyMeasurable) hi.norm
  · intro n
    filter_upwards with ζ
    by_cases hζ : ζ ∈ Metric.closedBall (0 : ℂ) (n:ℝ) <;> simp [hζ]
  · filter_upwards with ζ
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop ⌈‖ζ‖⌉₊] with n hn
    have hζ : ζ ∈ Metric.closedBall (0 : ℂ) (n : ℝ) := by
      simpa using (Nat.le_ceil ‖ζ‖).trans (Nat.cast_le.mpr hn)
    exact (indicator_of_mem hζ _).symm

end Muskat.Two
