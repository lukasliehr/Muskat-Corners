import Muskat.One.WeissMismatch

/-! # The finite stationary spectrum for corner blow-ups -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

private abbrev K : Set ℂ := closedBall 0 1

theorem weissEnergy_zero (A : Set ℂ) : weissEnergy A 0 = 0 := by
  simp [weissEnergy,weissDensity,gradientPair,spatialD,Pi.zero_def]

theorem weissEnergy_congr {u v : ℂ → ℝ} (A : Set ℂ) (he : EqOn u v (ball 0 1)) : weissEnergy A u = weissEnergy A v := by
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro z hz
  by_cases h : z ∈ ball 0 1
  · have hh := he.eventuallyEq_of_mem (isOpen_ball.mem_nhds h)
    simp [weissDensity,gradientPair,spatialD,hh.fderiv_eq (𝕜 := ℝ),he h]
  · have hh := diskFactor_zero (le_of_not_gt (fun hn => h (mem_ball_zero_iff.mpr hn)))
    simp [weissDensity,diskWeight,hh]

/-- The stationary energy is precisely the weighted field in the newly wetted
region, hence a nonzero homogeneous profile has strictly positive energy. -/
theorem stationary_energy_identity {L : ℝ≥0} (P : GraphObstacle L) (hom : HomogeneousQuadratic P.u) :
    weissEnergy (below P.initial)ᶜ P.u = ∫ z in K, diskWeight z * ((below P.initial)ᶜ.indicator P.u z) := by
  let A := (below P.initial)ᶜ
  let B := below P.current \ below P.initial
  have hA := (isOpen_below P.initial_lipschitz.continuous).measurableSet.compl
  have hB := (isOpen_below P.current_lipschitz.continuous).measurableSet.diff (isOpen_below P.initial_lipschitz.continuous).measurableSet
  have hz : WeakLap univ (0 : ℂ → ℝ) (density ∅) := by simp [WeakLap,density]
  have diff := weiss_difference (u := (0 : ℂ → ℝ)) hA MeasurableSet.empty hB (contDiff_const (c := (0:ℝ))) P.smooth hz P.poisson
  rw [weissEnergy_zero,sub_zero] at diff
  apply diff.trans
  apply setIntegral_congr_fun isClosed_closedBall.measurableSet
  intro z _
  have hQ := homogeneous_euler P.smooth hom z
  have e : radialDefect P.u z = 0 := sub_eq_zero.mpr hQ
  have z0 : radialDefect (0:ℂ→ℝ) z = 0 := by simp [radialDefect,Pi.zero_def]
  by_cases hi : z ∈ below P.initial
  · simp [e,z0,density,hi]
  · by_cases hc : z ∈ below P.current
    · simp [e,z0,density,hi,hc]; ring
    · have h := (P.bounds z).2
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt (show ¬z.im < P.current z.re from hc)))] at h
      have H := le_antisymm (by simpa using h : P.u z ≤ 0) (P.nonneg _)
      simp [H]

theorem stationary_energy_pos {L : ℝ≥0} (P : GraphObstacle L) (hom : HomogeneousQuadratic P.u) (hu : P.u ≠ 0)
    {s t : ℝ} (hi : P.initial = tangentGraph s t) (h0 : P.current 0 = 0) :
    0 < weissEnergy (below P.initial)ᶜ P.u := by
  have hB := (isOpen_below P.initial_lipschitz.continuous).measurableSet.compl
  let f (z : ℂ) := diskWeight z*((below P.initial)ᶜ.indicator P.u z)
  have he (z : ℂ) : f z = (below P.initial)ᶜ.indicator (fun z => diskWeight z*P.u z) z := by
    by_cases h : z ∈ below P.initial <;> simp [f,h]
  have hint : IntegrableOn f K := (funext he) ▸
    ((diskWeight_smooth.continuous.mul P.smooth.continuous).continuousOn.integrableOn_compact (isCompact_closedBall _ _)).indicator hB
  have hf (z : ℂ) : 0 ≤ f z := by by_cases h : z ∈ below P.initial <;> simp [f,h,diskWeight,mul_nonneg (sq_nonneg _) (P.nonneg z)]
  rw [stationary_energy_identity P hom]
  change 0 < ∫ z in K, f z
  by_contra! h
  have he0 := le_antisymm h (integral_nonneg hf)
  have ha := (integral_eq_zero_iff_of_nonneg hf hint).mp he0
  let U := ball (0:ℂ) 1 ∩ {z : ℂ | P.initial z.re < z.im}
  have O : IsOpen U := isOpen_ball.inter (isOpen_lt (P.initial_lipschitz.continuous.comp Complex.continuous_re) Complex.continuous_im)
  have sub : U ⊆ K := inter_subset_left.trans ball_subset_closedBall
  have hae : f =ᵐ[volume.restrict U] 0 := ae_mono (Measure.restrict_mono sub le_rfl) ha
  have hc : ContinuousOn f U := (diskWeight_smooth.continuous.mul P.smooth.continuous).continuousOn.congr
    (fun z hz => by unfold f; rw [indicator_of_mem (show z ∈ (below P.initial)ᶜ from not_lt.mpr (show P.initial z.re ≤ z.im from hz.2.le))]; rfl)
  have H := Measure.eqOn_open_of_ae_eq hae O hc continuousOn_const
  have zeros (z : ℂ) (hz : P.initial z.re < z.im) : P.u z = 0 := by
    let r := 1/(‖z‖+1)
    have hr : 0 < r := by dsimp [r]; positivity
    have hb : r • z ∈ ball (0:ℂ) 1 := by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      dsimp [r]; rw [one_div_mul_eq_div,div_lt_one (by positivity)]; linarith
    have hin : P.initial (r • z).re < (r • z).im := by
      rw [Complex.smul_re,Complex.smul_im,smul_eq_mul,smul_eq_mul,hi,tangentGraph_mul_pos s t z.re hr]
      exact mul_lt_mul_of_pos_left (hi ▸ hz) hr
    have HH := H (show r • z ∈ U from ⟨hb,hin⟩)
    change f (r • z) = 0 at HH
    simp only [f,indicator_of_mem (show r • z ∈ (below P.initial)ᶜ from not_lt.mpr hin.le),diskWeight,hom r hr] at HH
    exact (mul_eq_zero.mp ((mul_eq_zero.mp HH).resolve_left (sq_pos_of_pos (diskFactor_pos hb)).ne')).resolve_left (sq_pos_of_pos hr).ne'
  have noLift : P.current = P.initial := by
    funext x
    apply le_antisymm _ (P.nested x)
    by_contra! hl
    let z : ℂ := ⟨x,(P.current x+P.initial x)/2⟩
    have hp : 0 < P.u z := (Set.ext_iff.mp (P.positiveSet_of_ne_zero hu) z).mpr
      (show (P.current x+P.initial x)/2 < P.current x by linarith)
    exact hp.ne' (zeros z (show P.initial x < (P.current x+P.initial x)/2 by linarith))
  have hweak := P.poisson
  rw [noLift] at hweak
  have hw : WeakLap univ P.u 0 := by simpa [Pi.zero_def] using hweak
  have hhar := harmonic_of_weakLap_zero isOpen_univ P.smooth.continuous.continuousOn hw
  have hAna : AnalyticOnNhd ℝ P.u univ := fun z hz => HarmonicAt.analyticAt (hhar z hz)
  apply hu (hAna.eq_of_eventuallyEq analyticOnNhd_const (z₀ := Complex.I) ?_)
  have htip : P.initial Complex.I.re < Complex.I.im := by simp [hi,tangentGraph]
  filter_upwards [(isOpen_lt (P.initial_lipschitz.continuous.comp Complex.continuous_re) Complex.continuous_im).mem_nhds htip] with z h using zeros z h

end Muskat.Proof
