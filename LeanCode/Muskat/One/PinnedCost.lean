module

public import Muskat.One.TraceCost
public import Muskat.One.PinnedFlux

@[expose] public section

/-! # Integrability of the actual interior trace costs with a fixed pin -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem pinned_inner_integrable {L : ℝ≥0} (hg : LipschitzWith L g) {mL mR : ℝ}
    (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {y a e s : ℝ}, 0 < y → y*a ≤ r → 0 < e → e ≤ 1/2 →
      ∀ {b : RealField} (v : DiskObstacle e s b),
      let h (u : ℝ) := v.value (C.scaledMap y (u:ℂ))
      IntegrableOn (fun u => h u/u^2) (traceCore a) ∧
      IntegrableOn (fun u => h u^(3/2:ℝ)*‖C.scaledEdge y u‖/u^2) (traceCore a) := by
  obtain ⟨r,hr,H⟩ := C.compact_flank_bounds hg.continuous hs
  refine ⟨r,hr,?_⟩
  intro y a e s hy hya he he' b v h
  let G (u : ℝ) := C.scaledMap y (u:ℂ)
  have hc : Continuous G := (C.scaledMap_continuous y).comp Complex.continuous_ofReal
  have hh : Continuous h := v.continuous.comp hc
  have h₀ : G 0 = 0 := by simp [G,scaledMap]
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (show ball (0:ℂ) e ∈ 𝓝 (G 0) by rw [h₀]; exact ball_mem_nhds _ he))
  have hz (u : ℝ) (hu : |u| < δ) : h u = 0 := by
    have H' := mem_ball_zero_iff.mp (hd (mem_ball_zero_iff.mpr hu))
    change v.value (G u) = 0
    rw [v.boundary _ (fun h => H'.not_ge h.1.le),capLift_inner s (H'.le.trans he')]
  let J := {u : ℝ | δ ≤ |u| ∧ |u| ≤ a}
  have hJ : IsCompact J := (isCompact_closedBall (0:ℝ) a).of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
  let K := (fun u : ℝ => y*u) '' J
  obtain ⟨T,hT,M,hM,hbound⟩ := H (K := K) (hJ.image (f := fun u : ℝ => y*u) (by fun_prop)) (by
    rintro z ⟨u,hu,rfl⟩
    change 0 < |y*u| ∧ |y*u| ≤ r
    rw [abs_mul,abs_of_pos hy]
    exact ⟨mul_pos hy (hδ.trans_le hu.1),(mul_le_mul_of_nonneg_left hu.2 hy.le).trans hya⟩)
  have hnorm := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hy.ne').ae (C.normal_edgeDerivative hg)
  let B := y*M/C.rayRadius y
  have bpos : 0 < B := div_pos (mul_pos hy hM) (C.rayRadius_positive hy)
  have hB : ∀ᵐ u : ℝ, u ∈ J → ‖C.scaledEdge y u‖ ≤ B := by
    filter_upwards [hnorm] with u hu
    intro hJ
    have HH : ‖C.edgeDerivative (y*u)‖ ≤ M := by
      apply le_of_tendsto hu.norm
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hT)] with t ht htT
      exact (hbound (y*u) (mem_image_of_mem _ hJ) t ht (le_of_lt (show t<T from htT))).2
    rw [scaledEdge,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (C.rayRadius_positive hy)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left HH hy.le) (C.rayRadius_positive hy).le
  have hfin : volume (traceCore a) ≠ ⊤ := measure_ne_top_of_subset
    (s := closedBall (0:ℝ) a) (fun u hu => mem_closedBall_zero_iff.mpr hu.2.le) (isCompact_closedBall _ _).measure_ne_top
  have hn (u : ℝ) : 0 ≤ h u := (v.bounds _).1
  have hhs (u : ℝ) : h u ≤ s := (v.bounds _).2
  have hs₀ : 0 ≤ s := (hn 0).trans (hhs 0)
  constructor
  · apply (integrableOn_const hfin (C := s/δ^2)).mono' (hh.measurable.div (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards with u
    change ‖h u/u^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (hn _) (sq_nonneg _))]
    by_cases h : |u| < δ
    · simp [hz u h,div_nonneg hs₀ (sq_nonneg δ)]
    · exact div_le_div₀ hs₀ (hhs u) (sq_pos_of_pos hδ)
        (by simpa only [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg _)).mpr (le_of_not_gt h))
  · apply (integrableOn_const hfin (C := s^(3/2:ℝ)*B/δ^2)).mono'
      (((hh.measurable.pow_const (3/2:ℝ)).mul (C.scaledEdge_measurable y).norm).div
        (measurable_id.pow_const 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_of_ae hB,self_mem_ae_restrict (μ := (volume : Measure ℝ)) (measurableSet_traceCore a)] with u hBu hu
    change ‖h u^(3/2:ℝ)*‖C.scaledEdge y u‖/u^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (rpow_nonneg (hn _) _) (norm_nonneg _)) (sq_nonneg _))]
    by_cases h : |u| < δ
    · simp [hz u h,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0),div_nonneg (mul_nonneg (rpow_nonneg hs₀ _) bpos.le) (sq_nonneg δ)]
    · have hJ : u ∈ J := ⟨le_of_not_gt h,hu.2.le⟩
      exact div_le_div₀ (mul_nonneg (rpow_nonneg hs₀ _) bpos.le)
        (mul_le_mul (rpow_le_rpow (hn u) (hhs u) (by norm_num)) (hBu hJ) (norm_nonneg _) (rpow_nonneg hs₀ _))
        (sq_pos_of_pos hδ) (by simpa only [sq_abs] using (sq_le_sq₀ hδ.le (abs_nonneg _)).mpr hJ.1)

end Muskat.Proof.CornerChart
