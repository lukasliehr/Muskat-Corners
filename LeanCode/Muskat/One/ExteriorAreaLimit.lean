module

public import Muskat.One.ExteriorArea
public import Muskat.One.PinnedFlux
public import Muskat.Analysis.RectangleSlices
public import Muskat.Analysis.SectionEnergy

@[expose] public section

/-! # Letting the bottom of the reflected rectangle reach the diameter -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff ComplexConjugate
namespace Muskat.Proof

theorem upperRect_subset_exteriorRect {t : ℝ} (ht : 0 < t) (a : ℝ) :
    upperRect (4*a) t ⊆ exteriorRect a :=
  fun _ hz => ⟨⟨hz.1,hz.2.1,ht.le.trans hz.2.2.1,hz.2.2.2⟩,ht.trans_le hz.2.2.1⟩

theorem integral_upperRect_tendsto {a : ℝ} {f : ℂ → ℝ} (hf : IntegrableOn f (exteriorRect a)) :
    Tendsto (fun t => ∫ z in upperRect (4*a) t, f z) (𝓝[>] 0) (𝓝 (∫ z in exteriorRect a, f z)) := by
  let μ := volume.restrict (exteriorRect a)
  let A (t : ℝ) := upperRect (4*a) t
  have hm (t : ℝ) : MeasurableSet (A t) := (upperRect_compact _ _).measurableSet
  have H : Tendsto (fun t => ∫ z, (A t).indicator f z ∂μ) (𝓝[>] 0) (𝓝 (∫ z, f z ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖f z‖)
      (Eventually.of_forall fun t => hf.aestronglyMeasurable.indicator (hm t)) ?_ hf.norm ?_
    · apply Eventually.of_forall
      intro t; filter_upwards with z
      by_cases hz : z ∈ A t <;> simp [hz]
    · filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) (measurableSet_exteriorRect a)] with z hz
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz.2)] with t ht
      have hh : z ∈ A t := ⟨hz.1.1,hz.1.2.1,le_of_lt (show t<z.im from ht),hz.1.2.2.2⟩
      simp [hh]
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  rw [integral_indicator (hm t)]
  change (∫ z, f z ∂(volume.restrict (exteriorRect a)).restrict (A t)) = _
  rw [Measure.restrict_restrict (hm t),inter_eq_left.mpr (upperRect_subset_exteriorRect ht a)]

theorem CornerChart.exterior_area_of_strips {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)
    {a y e s B : ℝ} (hy : 0 < y) (ha : 0 < a) {b : RealField} (V : DiskObstacle e s b) :
    let F := (C.scaledChart hy).reflectedMap
    let d (z : ℂ) := (exteriorWeight ha z)^2*(‖deriv (C.scaledMap y) (conj z)‖^2*
      (gradientPair V.value V.value (F z)+V.value (F z)))
    let bottom (t : ℝ) := -(∫ x in Icc (-(4*a)) (4*a), exteriorWeight ha ⟨x,t⟩^2*V.value (F ⟨x,t⟩)*fluxY F V.value ⟨x,t⟩)
    IntegrableOn d (exteriorRect a) → Tendsto bottom (𝓝[>] 0) (𝓝 (C.exteriorFlux ha y V.value)) →
    (∀ t ∈ Ioc 0 (4*a), (∫ z in upperRect (4*a) t, d z) ≤ 4*(bottom t+B*s^2)) →
    0 ≤ C.exteriorFlux ha y V.value+B*s^2 ∧
      C.exteriorArea hy ha V.value ≤ ENNReal.ofReal (4*(C.exteriorFlux ha y V.value+B*s^2)) := by
  intro F d bottom hi hlim hstrip
  have H := le_of_tendsto_of_tendsto (integral_upperRect_tendsto hi) ((hlim.add_const (B*s^2)).const_mul 4) (by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds (show 0<4*a by positivity))] with t ht ht'
    exact hstrip t ⟨ht,le_of_lt (show t<4*a from ht')⟩)
  have hn (z : ℂ) : 0 ≤ d z := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
    (add_nonneg (gradientPair_nonneg ..) (V.bounds _).1))
  have hnon : 0 ≤ ∫ z in exteriorRect a, d z := integral_nonneg hn
  refine ⟨by linarith,?_⟩
  change (∫⁻ z in exteriorRect a, ENNReal.ofReal (d z)) ≤ _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact ENNReal.ofReal_le_ofReal H

end Muskat.Proof
