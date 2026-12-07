import Muskat.One.StationaryEnergy
import Muskat.Analysis.StationaryLimit

/-! # Selection of a stationary energy at small or large scales -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

private abbrev K : Set ℂ := closedBall 0 1

/-- The energy on the unit scale is bounded uniformly in every centered flow. -/
theorem centered_energy_bound (L : ℝ≥0) : ∃ M : ℝ, ∀ P : GraphObstacle L, P.current 0 = 0 →
    ∀ A : Set ℂ, |weissEnergy A P.u| ≤ M := by
  obtain ⟨C,hC,H⟩ := centered_unit_bounds L
  let M := 2*C*C+2*C+8*C^2
  refine ⟨M*volume.real K, fun P hp A => ?_⟩
  change ‖∫ z in K, weissDensity A P.u z‖ ≤ _
  apply norm_setIntegral_le_of_norm_le_const_ae (f := weissDensity A P.u) (μ := volume) (isCompact_closedBall (0:ℂ) 1).measure_lt_top
  filter_upwards [ae_restrict_mem (μ := volume) (isClosed_closedBall (x := (0:ℂ)) (ε := 1)).measurableSet] with z hz
  obtain ⟨h₁,h₂,_⟩ := H P hp z hz
  have hu : |P.u z| ≤ C := h₁
  have hD : |gradientPair P.u P.u z| ≤ 2*C*C := (abs_gradientPair_le ..).trans (by gcongr)
  have he : |density A z| ≤ 1 := by by_cases h : z ∈ A <;> simp [density,h]
  have hk : |diskFactor z| ≤ 1 := by rw [abs_of_nonneg (diskFactor_nonneg _)]; exact diskFactor_le_one z
  have hw : |diskWeight z| ≤ 1 := by simp [diskWeight, abs_of_nonneg (diskFactor_nonneg z),pow_le_one₀ (diskFactor_nonneg z) (diskFactor_le_one z)]
  change |diskWeight z*(gradientPair P.u P.u z+2*density A z*P.u z) - 8*diskFactor z*(P.u z)^2| ≤ _
  apply (abs_sub ..).trans
  dsimp [M]
  rw [abs_mul,abs_mul, abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<8)]
  calc
    _ ≤ 1*(2*C*C+2*1*C)+8*1*C^2 := by
      gcongr
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      gcongr
    _ = _ := by ring

/-- The values of the stationary models for a two-flank initial graph. -/
def stationarySpectrum (L : ℝ≥0) (s t : ℝ) : Set ℝ := insert 0 {a | ∃ Q : GraphObstacle L,
  Q.initial = tangentGraph s t ∧ Q.current 0 = 0 ∧ HomogeneousQuadratic Q.u ∧ Q.u ≠ 0 ∧
  a = weissEnergy (below (tangentGraph s t))ᶜ Q.u}

theorem stationarySpectrum_finite (L : ℝ≥0) (s t : ℝ) : (stationarySpectrum L s t).Finite := by
  apply Set.Finite.insert
  apply Set.Subsingleton.finite
  rintro a ⟨P,hP,hP₀,hPh,hPu,ha⟩ b ⟨Q,hQ,hQ₀,hQh,hQu,hb⟩
  rcases eq_or_ne s t with rfl | h
  · have H : P.initial = fun x => s*x := by rw [hP]; funext z; simp [tangentGraph]
    exact (hPu (flat_homogeneous_zero P hPh H hP₀)).elim
  · rw [ha,hb,(homogeneous_cone_unique P Q hPh hQh hPu hQu h hP hQ hP₀ hQ₀).1]

def logProfile {L : ℝ≥0} (P : GraphObstacle L) (e s : ℝ) := P.rescale 0 (Real.exp_pos (e*s))

private theorem current_zero {L : ℝ≥0} {P : GraphObstacle L} (hp : P.current 0 = 0) (e s : ℝ) :
    (logProfile P e s).current 0 = 0 := by simp [logProfile,GraphObstacle.rescale,rescaleGraph,hp]

private theorem eval_limit {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F] {f : ℕ → E → F} {g : E → F}
    (h : TendstoLocallyUniformly f g atTop) (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ x)

/-- For either logarithmic direction any sequence of centered profiles contains
a C¹-convergent subsequence with the prescribed limiting initial graph. -/
theorem scale_cluster {L : ℝ≥0} (P : GraphObstacle L) (hp : P.current 0 = 0) (e : ℝ) {g : ℝ → ℝ}
    (hinit : ∀ x, Tendsto (fun s => (logProfile P e s).initial x) atTop (𝓝 (g x))) (s : ℕ → ℝ) (hs : Tendsto s atTop atTop) :
    ∃ (Q : GraphObstacle L) (σ : ℕ → ℕ), StrictMono σ ∧ Q.initial = g ∧ Q.current 0 = 0 ∧
      TendstoLocallyUniformly (fun n => (logProfile P e (s (σ n))).current) Q.current atTop ∧
      TendstoLocallyUniformly (fun n => (logProfile P e (s (σ n))).u) Q.u atTop ∧
      TendstoLocallyUniformly (fun n => fderiv ℝ (logProfile P e (s (σ n))).u) (fderiv ℝ Q.u) atTop := by
  let S n := logProfile P e (s n)
  have h₀ : Tendsto (fun n => (S n).initial 0) atTop (𝓝 (g 0)) := (hinit 0).comp hs
  obtain ⟨M,hM⟩ := (isBounded_range_of_tendsto _ h₀).subset_closedBall 0
  obtain ⟨Q,σ,hσ,hI,hC,hu,hd⟩ := GraphObstacle.compactness S (M := |M|) (fun n =>
    (mem_closedBall_zero_iff.mp (hM (mem_range_self n))).trans (le_abs_self M))
    (fun n => by change |(logProfile P e (s n)).current 0| ≤ _; simp [current_zero hp])
  refine ⟨Q,σ,hσ,funext (fun x => tendsto_nhds_unique (eval_limit hI x) ((hinit x).comp (hs.comp hσ.tendsto_atTop))),
    tendsto_nhds_unique (eval_limit hC 0) ?_, hC,hu,hd⟩
  simp [S,current_zero hp]

/-- The logarithmic Weiss energy has a finite stationary limit. The hypothesis
on the initial graph is pointwise and holds for both tangent-cone blow-ups and
flat-initial blow-downs. -/
theorem weiss_energy_limit {L : ℝ≥0} (P : GraphObstacle L) (hp : P.current 0 = 0) {e : ℝ} (he : e^2 = 1)
    {s t : ℝ} (hinit : ∀ x, Tendsto (fun τ => (logProfile P e τ).initial x) atTop (𝓝 (tangentGraph s t x))) :
    ∃ a : ℝ, a ∈ stationarySpectrum L s t ∧
      Tendsto (fun τ => weissEnergy (below (tangentGraph s t))ᶜ (logProfile P e τ).u) atTop (𝓝 a) := by
  let g := tangentGraph s t
  let A := (below g)ᶜ
  have cg : Continuous g := by
    have hl : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y =>
      le_of_tendsto ((hinit x).dist (hinit y)) (Eventually.of_forall (fun n => (logProfile P e n).initial_lipschitz.dist_le_mul x y))
    exact hl.continuous
  have hA := (isOpen_below cg).measurableSet.compl
  let S := logProfile P e
  let w (τ : ℝ) := e*weissEnergy A (S τ).u
  let d (τ : ℝ) := weissDissipation (S τ).u + weissMismatch A (S τ)
  have hd (τ : ℝ) : HasDerivAt w (d τ) τ := by
    have H := weiss_scale_variation P hA (Real.exp_pos (e*τ))
    have hR := ((hasDerivAt_id τ).const_mul e).exp
    have hs := (H.comp (h := fun x => Real.exp (e*x)) τ hR).const_mul e
    apply hs.congr_deriv
    change e * (_ / Real.exp (e*τ) * (Real.exp (e*τ) * (e*1))) = _
    change e * (d τ / Real.exp (e*τ) * (Real.exp (e*τ) * (e*1))) = d τ
    field_simp
    linear_combination d τ * he
  obtain ⟨M,hM⟩ := centered_energy_bound L
  have hb (τ) : |w τ| ≤ |e| * M := by
    unfold w; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hM _ (current_zero hp _ _) A) (abs_nonneg _)
  let Z := (fun x : ℝ => e*x) '' stationarySpectrum L s t
  have hfin : Z.Finite := (stationarySpectrum_finite L s t).image _
  have hseq (τ ε : ℕ → ℝ) (v : ℝ) (hτ : Tendsto τ atTop atTop) (hv : Tendsto (w ∘ τ) atTop (𝓝 v))
      (hε : Tendsto ε atTop (𝓝 0)) (hder : ∀ n, d (τ n) ≤ ε n) : v ∈ Z := by
    obtain ⟨Q,σ,hσ,hg,h0,_,hu,hD⟩ := scale_cluster P hp e hinit τ hτ
    let N (n : ℕ) := S (τ (σ n))
    have hts := hτ.comp hσ.tendsto_atTop
    have hm := weissMismatch_limit N (fun n => current_zero hp _ _) cg (fun x => (hinit x).comp hts)
    have H := weiss_values_tendsto hA (fun n => (N n).smooth) Q.smooth hu hD
    have hsource : (fun n => d (τ (σ n))) = fun n => weissDissipation (N n).u + weissMismatch A (N n) := rfl
    have hneg : weissDissipation Q.u+0 ≤ 0 := le_of_tendsto_of_tendsto' (H.2.add hm) (hε.comp hσ.tendsto_atTop)
      (fun n => hder (σ n))
    have hzero := le_antisymm (by linarith : weissDissipation Q.u ≤ 0) (weissDissipation_nonneg Q.u)
    obtain ⟨B,hB,hBi,hB₀,heB⟩ := stationary_extension Q hg h0 hzero
    have equ := weissEnergy_congr A heB
    have val := tendsto_nhds_unique (hv.comp hσ.tendsto_atTop) (H.1.const_mul e)
    refine ⟨weissEnergy A B.u,?_,?_⟩
    · by_cases h : B.u = 0
      · simp [stationarySpectrum,h,weissEnergy_zero]
      · exact Or.inr ⟨B,hBi.trans hg,hB₀,hB,h,rfl⟩
    · exact (congrArg (e*·) equ).trans val.symm
  obtain ⟨a,⟨b,hb',rfl⟩,hlim⟩ := isolated_stationary_limit_of_sequences hd hb hfin hseq
  refine ⟨b,hb',?_⟩
  have hMul : e*e = 1 := by simpa [sq] using he
  simpa [w,← mul_assoc,hMul] using hlim.const_mul e

end Muskat.Proof
