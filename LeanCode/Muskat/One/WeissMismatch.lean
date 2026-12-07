import Muskat.One.Stationary

/-! # The initial-graph mismatch and uniform bounds for Weiss energies -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

private abbrev K : Set ℂ := closedBall 0 1

/-- The error when the fixed reference cone differs from the current initial graph. -/
def weissMismatch {L : ℝ≥0} (A : Set ℂ) (P : GraphObstacle L) : ℝ :=
  ∫ z in K, 2*diskWeight z*(density A z-density (below P.current \ below P.initial) z)*radialDefect P.u z

private theorem ms {L : ℝ≥0} (P : GraphObstacle L) : MeasurableSet (below P.current \ below P.initial) :=
  (isOpen_below P.current_lipschitz.continuous).measurableSet.diff (isOpen_below P.initial_lipschitz.continuous).measurableSet

private theorem den_int {A : Set ℂ} (hA : MeasurableSet A) {f : ℂ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun z => density A z * f z) K := by
  simp only [density_mul]
  exact (hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).indicator hA

private theorem err_int {L : ℝ≥0} {A : Set ℂ} (hA : MeasurableSet A) (P : GraphObstacle L) :
    IntegrableOn (fun z => 2*diskWeight z*(density A z-density (below P.current \ below P.initial) z)*radialDefect P.u z) K := by
  have hf : Continuous (fun z => 2*diskWeight z * radialDefect P.u z) :=
    (continuous_const.mul diskWeight_smooth.continuous).mul (radialDefect_continuous P.smooth)
  apply ((den_int hA hf).sub (den_int (ms P) hf)).congr (ae_of_all _ (fun z => ?_))
  simp only [Pi.sub_apply]; ring

/-- The derivative is dissipation plus the source error after passing to logarithmic radius. -/
theorem weiss_scale_variation {L : ℝ≥0} (P : GraphObstacle L) {A : Set ℂ} (hA : MeasurableSet A)
    {r : ℝ} (hr : 0 < r) : let S := P.rescale 0 hr
    HasDerivAt (fun s => weissEnergy A (rescaleField P.u 0 s))
      ((weissDissipation S.u + weissMismatch A S)/r) r := by
  intro S
  apply (weiss_scale_derivative P hA hr).congr_deriv
  have hi : IntegrableOn (fun z => 8*diskFactor z*(radialDefect S.u z)^2) K := (((continuous_const.mul diskFactor_continuous).mul ((radialDefect_continuous S.smooth).pow 2)) :
    Continuous (fun z => 8*diskFactor z*(radialDefect S.u z)^2)).continuousOn.integrableOn_compact (isCompact_closedBall 0 1)
  unfold weissDissipation weissMismatch
  rw [← integral_add hi (err_int hA S),← integral_div]
  congr 1; funext z
  have he : scaledSource P r z = density (below S.current \ below S.initial) z := congrFun (scaledSource_eq P hr) z
  rw [he]
  change (radialDefect S.u z/r)*(2*diskWeight z*(density A z-density (below S.current \ below S.initial) z)+8*diskFactor z*radialDefect S.u z) = _
  ring

/-- A field and its first derivatives are bounded by absolute functions of `L`
on the unit disk whenever the current graph passes through the origin. -/
theorem centered_unit_bounds (L : ℝ≥0) : ∃ C > 0, ∀ P : GraphObstacle L, P.current 0 = 0 →
    ∀ z ∈ K, ‖P.u z‖ ≤ C ∧ ‖fderiv ℝ P.u z‖ ≤ C ∧ |radialDefect P.u z| ≤ 3*C := by
  obtain ⟨Cg,hCg,hgrad⟩ := obstacle_gradient_bound
  let B := 16*((L:ℝ)+1)^2
  let C := B+Cg*B+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun P hp z hz => ?_⟩
  have hz' := mem_closedBall_zero_iff.mp hz
  have hL := P.current_lipschitz.dist_le_mul z.re 0
  simp only [Real.dist_eq,hp,sub_zero] at hL
  have h1 := (P.bounds z).2
  have hh : max 0 (P.current z.re-z.im) ≤ (L:ℝ)+1 := by
    refine max_le (by positivity) ?_
    have hg := mul_le_mul_of_nonneg_left (z.abs_re_le_norm.trans hz') L.coe_nonneg
    linarith [le_abs_self (P.current z.re), neg_abs_le z.im, z.abs_im_le_norm.trans hz']
  have Hu : ‖P.u z‖ ≤ B := by
    rw [Real.norm_eq_abs,abs_of_nonneg (P.nonneg _)]
    apply h1.trans
    exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (le_max_left _ _) (by positivity)).mpr hh) (by norm_num)
  have Hg := hgrad (ms P) P.smooth P.nonneg P.poisson z
  have hnorm : ‖fderiv ℝ P.u z‖ ≤ C := by
    dsimp [C]
    rw [Real.norm_eq_abs,abs_of_nonneg (P.nonneg _)] at Hu
    nlinarith [mul_le_mul_of_nonneg_left Hu hCg.le, sq_nonneg (‖fderiv ℝ P.u z‖-1)]
  have hu : ‖P.u z‖ ≤ C := Hu.trans (by dsimp [C]; linarith [mul_nonneg hCg.le hB.le])
  have hd := (fderiv ℝ P.u z).le_opNorm z
  refine ⟨hu,hnorm,(abs_sub ..).trans ?_⟩
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  change |(fderiv ℝ P.u z) z| ≤ _ at hd
  nlinarith [mul_le_mul hnorm hz' (norm_nonneg z) hC.le,show |P.u z| ≤ C from hu]

/-- The source error converges to zero whenever the old rescaled graphs converge
to the reference graph. Outside the positivity set both the field and the
radial derivative vanish. -/
theorem weissMismatch_limit {L : ℝ≥0} (P : ℕ → GraphObstacle L) (hp : ∀ n, (P n).current 0 = 0)
    {g : ℝ → ℝ} (hg : Continuous g) (ht : ∀ x, Tendsto (fun n => (P n).initial x) atTop (𝓝 (g x))) :
    Tendsto (fun n => weissMismatch (below g)ᶜ (P n)) atTop (𝓝 0) := by
  obtain ⟨M,hM,H⟩ := centered_unit_bounds L
  let f (n : ℕ) (z : ℂ) := 2*diskWeight z*(density (below g)ᶜ z-density (below (P n).current \ below (P n).initial) z)*radialDefect (P n).u z
  have hK := isCompact_closedBall (0:ℂ) 1
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by simpa using hK.measure_lt_top (μ := volume)⟩
  have he := tendsto_integral_of_dominated_convergence (μ := volume.restrict K) (F := f) (f := fun _ => 0) (fun _ => 12*M)
    (fun n => (err_int (isOpen_below hg).measurableSet.compl (P n)).aestronglyMeasurable) (integrable_const _)
    (fun n => by
      filter_upwards [ae_restrict_mem hK.measurableSet] with z hz
      have hd (A : Set ℂ) : |density A z| ≤ 1 := by by_cases h : z ∈ A <;> simp [density,h]
      have hf : |diskWeight z| ≤ 1 := by
        simp [diskWeight, abs_of_nonneg (diskFactor_nonneg z),pow_le_one₀ (diskFactor_nonneg z) (diskFactor_le_one z)]
      have hp := (H (P n) (hp n) z hz).2.2
      unfold f
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      have hab := (abs_sub ..).trans (add_le_add (hd (below g)ᶜ) (hd (below (P n).current \ below (P n).initial)))
      calc
        _ ≤ (2*1*(1+1))*(3*M) := by gcongr
        _ = _ := by ring)
    (by
      have hnull : ∀ᵐ z : ℂ, z.im ≠ g z.re := by simpa [ae_iff] using volume_graph_zero hg.measurable
      filter_upwards [ae_restrict_of_ae (s := K) hnull] with z hz
      have hsame : ∀ᶠ n in atTop, z ∈ below (P n).initial ↔ z ∈ below g := by
        rcases lt_or_gt_of_ne hz with h | h
        · filter_upwards [ht z.re (Ioi_mem_nhds h)] with n hn using iff_of_true hn h
        · filter_upwards [ht z.re (Iio_mem_nhds h)] with n hn
          change z.im < (P n).initial z.re ↔ z.im < g z.re
          exact iff_of_false (not_lt.mpr (le_of_lt (show (P n).initial z.re < z.im from hn))) (not_lt.mpr h.le)
      apply tendsto_const_nhds.congr'
      filter_upwards [hsame] with n hn
      by_cases hcur : z ∈ below (P n).current
      · by_cases h : z ∈ below g
        · simp [f,density,h,hn.mpr h]
        · have hs : z ∉ below (P n).initial := hn.not.mpr h
          simp [f,density,h,hcur,hs]
      · have hb := ((P n).bounds z).2
        rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt (show ¬z.im < (P n).current z.re from hcur)))] at hb
        have hzero := le_antisymm (by simpa using hb : (P n).u z ≤ 0) ((P n).nonneg z)
        have hmin : IsLocalMin (P n).u z := Eventually.of_forall (fun w => hzero ▸ (P n).nonneg w)
        simp [f,radialDefect,hmin.fderiv_eq_zero,hzero])
  simpa [weissMismatch,f] using he

end Muskat.Proof
