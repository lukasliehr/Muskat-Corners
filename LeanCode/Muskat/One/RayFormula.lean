module

public import Muskat.Analysis.PoissonRatio
public import Muskat.Analysis.Submean
public import Muskat.One.ChartHomeomorph
public import Muskat.One.Amplification

@[expose] public section

/-! # The Poisson formula along the canonical pressure ray -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem witness_harmonic_initial (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) :
    HarmonicOnNhd (witness S t) (below (S.f 0)) := by
  obtain ⟨L,hL⟩ := S.lipschitz
  rcases ht.eq_or_lt with rfl | ht
  · rw [witness_of_nonpos S le_rfl]
    exact harmonicOnNhd_const 0
  exact harmonic_of_weakLap_zero (isOpen_below hL.continuous)
    (witness_continuous S _).continuousOn (obstacle_weakLap_initial (witness_spec S ht) hL.continuous)

/-- The real trace is taken on the homeomorphic closure of the pressure chart. -/
def rayTrace (S : OneFluid) (F : ℂ → ℂ) (t u : ℝ) : ℝ := witness S t (F u)

theorem witness_halfPoisson (S : OneFluid) {x₀ t : ℝ} (ht : 0 < t)
    (F : ℂ ≃ₜ ℂ) (hF : IsPressureCoordinate S x₀ F)
    (hB : ∀ u : ℝ, (F u).im = S.f 0 (F u).re) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    witness S t (F ⟨x,-y⟩) = t*y + halfPoisson (rayTrace S F t) ⟨x,-y⟩ := by
  let D := below (S.f 0)
  let H := {z : ℂ | z.im < 0}
  let b := fun z : ℂ => witness S t (F z) - t * S.p 0 (F z)
  have hc : Continuous b := ((witness_continuous S t).comp F.continuous).sub
    (((S.pressure 0 le_rfl).1.comp F.continuous).const_mul t)
  have hU : IsOpen H := isOpen_lt Complex.continuous_im continuous_const
  have hh : HarmonicOnNhd b H := by
    intro z hz
    have hfa : AnalyticAt ℂ F z := hF.1.analyticAt (hU.mem_nhds hz)
    have hfz := hF.2.1.mapsTo hz
    exact (harmonicAt_comp_analytic (witness_harmonic_initial S ht.le _ hfz) hfa).sub
      ((harmonicAt_comp_analytic ((S.pressure 0 le_rfl).2.1 _ hfz) hfa).const_smul (c := t))
  have hb (u : ℝ) : b u = rayTrace S F t u := by
    have hout : F u ∉ D := by
      change ¬ (F u).im < S.f 0 (F u).re
      simp [hB]
    simp [b, rayTrace, (S.pressure 0 le_rfl).2.2.2.1 (F u) hout]
  obtain ⟨M,hM⟩ := (loading_defect S ht).1
  have hbounded (z : ℂ) : |b z| ≤ M := by
    dsimp [b]
    rw [abs_of_nonneg (hM (F z)).1]
    exact (hM (F z)).2
  have hnon (u : ℝ) : 0 ≤ b u := (hM (F u)).1
  let z : ℂ := ⟨x,-y⟩
  have hz : z ∈ H := neg_lt_zero.mpr hy
  have hrep := eq_halfPoisson_of_bounded hc hh hnon hbounded hz
  change b z = halfPoisson (fun u : ℝ => b u) z at hrep
  simp_rw [hb] at hrep
  change witness S t (F z) - t * S.p 0 (F z) = _ at hrep
  have hP : S.p 0 (F z) = y := by simpa [z] using hF.2.2.2.2 z hz
  rw [hP] at hrep
  linarith only [hrep]

theorem pressure_ray_formula (S : OneFluid) {x₀ t : ℝ} (ht : 0 < t)
    (F : ℂ ≃ₜ ℂ) (hF : IsPressureCoordinate S x₀ F)
    (hB : ∀ u : ℝ, (F u).im = S.f 0 (F u).re) {y : ℝ} (hy : 0 < y) :
    potential S.p t (pressureRay F y) / y =
      t + π⁻¹ * ∫ u : ℝ, rayTrace S F t u / (u^2+y^2) := by
  have hrep := witness_halfPoisson S ht F hF hB 0 hy
  have he : (⟨0,-y⟩ : ℂ) = -(y:ℂ)*Complex.I := by apply Complex.ext <;> simp
  rw [halfPoisson_formula _ _ hy, he] at hrep
  simp only [sub_zero] at hrep
  have hf (u : ℝ) : rayTrace S F t u * y / (u^2 + y^2) =
      y * (rayTrace S F t u / (u^2 + y^2)) := by ring
  simp_rw [hf] at hrep
  rw [integral_const_mul] at hrep
  rw [← witness_eq_potential S ht.le]
  change witness S t (F (-(y:ℂ)*Complex.I)) / y = _
  apply (div_eq_iff hy.ne').mpr
  linarith only [hrep]

/-- Every normalized chart has the same ray ratio. Its trace measure here
has a bounded continuous nonnegative density, given by a canonical chart. -/
theorem exists_ray_trace (S : OneFluid) {x₀ t : ℝ} (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) :
    ∃ k : ℝ → ℝ, Continuous k ∧ (∀ u, 0 ≤ k u) ∧ (∃ M, ∀ u, |k u| ≤ M) ∧
      ∀ y > 0, potential S.p t (pressureRay F y) / y = t + poissonRatio k y := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨0, continuous_const, fun _ => le_rfl, ⟨0, by simp⟩, by simp [potential, poissonRatio]⟩
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨B,hB⟩ := S.bounded
  obtain ⟨G,hG₀,hbij,han,_,hp,hedge,_⟩ :=
    exists_normalized_pressure_chart hL hB (S.pressure 0 le_rfl) x₀
  have hG : IsPressureCoordinate S x₀ G :=
    ⟨han.differentiableOn,hbij,hG₀,G.continuous.continuousWithinAt,fun z hz => hp z hz⟩
  refine ⟨rayTrace S G t, (witness_continuous S _).comp (G.continuous.comp Complex.continuous_ofReal),
    fun u => witness_nonneg S t _, ?_, ?_⟩
  · obtain ⟨M,hM⟩ := (loading_defect S ht).1
    use M
    intro u
    have hz : G (u:ℂ) ∉ below (S.f 0) := by
      change ¬ (G (u:ℂ)).im < S.f 0 (G (u:ℂ)).re
      rw [hedge]
      exact lt_irrefl _
    have h := (hM (G u)).2
    simpa [rayTrace, (S.pressure 0 le_rfl).2.2.2.1 _ hz, abs_of_nonneg (witness_nonneg S t _)] using h
  · intro y hy
    have he := pressureCoordinate_unique hF hG (x := -(y:ℂ) * Complex.I)
      (by change (-(y:ℂ) * Complex.I).im < 0; simpa using hy)
    simpa only [pressureRay, he, poissonRatio] using (pressure_ray_formula S ht G hG hedge hy)

/-- The load ratios increase as the positive pressure level approaches zero. -/
theorem rayRatio_antitone (S : OneFluid) {x₀ t : ℝ} (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) :
    AntitoneOn (fun y => potential S.p t (pressureRay F y) / y) (Ioi 0) := by
  obtain ⟨k,hk,hn,⟨M,hM⟩,he⟩ := exists_ray_trace S ht hF
  intro y hy z hz hyz
  dsimp only
  rw [he y hy, he z hz]
  exact add_le_add_right (poissonRatio_antitone hk.measurable hn hM hy hz hyz) t

theorem rayRatio_doubling (S : OneFluid) {x₀ t : ℝ} (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) {y : ℝ} (hy : 0 < y) :
    potential S.p t (pressureRay F y) / y ≤
      4 * (potential S.p t (pressureRay F (2*y)) / (2*y)) := by
  obtain ⟨k,hk,hn,⟨M,hM⟩,he⟩ := exists_ray_trace S ht hF
  rw [he y hy, he (2*y) (by positivity)]
  linarith [poissonRatio_doubling hk.measurable hn hM hy]

/-- Initial hydrostatic loading gives a pointwise lower bound for each ray ratio. -/
theorem time_le_rayRatio (S : OneFluid) {x₀ t : ℝ} (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) {y : ℝ} (hy : 0 < y) :
    t ≤ potential S.p t (pressureRay F y) / y := by
  obtain ⟨k,_,hn,_,he⟩ := exists_ray_trace S ht hF
  rw [he y hy]
  exact le_add_of_nonneg_right <| mul_nonneg (by positivity)
    (integral_nonneg (fun u => div_nonneg (hn u) (by positivity)))

theorem time_le_loadFactor (S : OneFluid) {x₀ t : ℝ} (ht : 0 ≤ t) {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) : ENNReal.ofReal t ≤ loadFactor S F t :=
  (ENNReal.ofReal_le_ofReal (time_le_rayRatio S ht hF zero_lt_one)).trans (ray_load_le S F t zero_lt_one)

end Muskat.Proof
