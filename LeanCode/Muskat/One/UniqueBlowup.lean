module

public import Muskat.One.ConeLimit

@[expose] public section

/-! # Unique limits of the rescaled free graph and obstacle field -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem unique_stationary_field {L : ℝ≥0} (P Q : GraphObstacle L) {s t : ℝ}
    (hi : P.initial = tangentGraph s t) (hj : Q.initial = tangentGraph s t)
    (hP : HomogeneousQuadratic P.u) (hQ : HomogeneousQuadratic Q.u)
    (hp0 : P.current 0 = 0) (hq0 : Q.current 0 = 0)
    (hE : weissEnergy (below (tangentGraph s t))ᶜ P.u = weissEnergy (below (tangentGraph s t))ᶜ Q.u) :
    P.u = Q.u ∧ P.current = Q.current := by
  have Z (P : GraphObstacle L) (hp : P.u = 0) : P.current = P.initial := by
    have H := P.reconstruction
    rw [hp] at H
    simp only [Pi.zero_apply,lt_self_iff_false,setOf_false,union_empty] at H
    funext x
    exact le_antisymm (le_of_not_gt fun h => (lt_irrefl (P.initial x))
      ((Set.ext_iff.mp H (apex P.initial x)).mp h)) (P.nested x)
  have W (P : GraphObstacle L) (hi : P.initial = tangentGraph s t) (hp : HomogeneousQuadratic P.u)
      (hn : P.u ≠ 0) (h0 : P.current 0 = 0) : 0 < weissEnergy (below (tangentGraph s t))ᶜ P.u := by
    rw [← hi]; exact stationary_energy_pos P hp hn hi h0
  by_cases hp : P.u = 0
  · have hq : Q.u = 0 := by
      by_contra hn
      rw [hp,weissEnergy_zero] at hE
      exact (W Q hj hQ hn hq0).ne' hE.symm
    exact ⟨hp.trans hq.symm,(Z P hp).trans (hi.trans (hj.symm.trans (Z Q hq).symm))⟩
  · have hq : Q.u ≠ 0 := fun h => (W P hi hP hp hp0).ne' (hE.trans (by simp [h,weissEnergy_zero]))
    rcases eq_or_ne s t with rfl | h
    · exact (hp (flat_homogeneous_zero P hP (s := s) (by rw [hi]; funext z; simp [tangentGraph]) hp0)).elim
    · exact homogeneous_cone_unique P Q hP hQ hp hq h hi hj hp0 hq0

theorem local_limit_of_subsequences {E F : Type*} [NormedAddCommGroup E] [ProperSpace E] [PseudoMetricSpace F]
    {f : ℝ → E → F} {g : E → F}
    (H : ∀ s : ℕ → ℝ, Tendsto s atTop atTop → ∃ σ : ℕ → ℕ, StrictMono σ ∧ TendstoLocallyUniformly (fun n => f (s (σ n))) g atTop) :
    TendstoLocallyUniformly f g atTop := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  by_contra h
  have H' : ∃ᶠ t : ℝ in atTop, ∃ z ∈ K, ε ≤ dist (g z) (f t z) := by simpa [Filter.Frequently,not_forall] using h
  have hf (n : ℕ) : ∃ t : ℝ, (n:ℝ) ≤ t ∧ ∃ z ∈ K, ε ≤ dist (g z) (f t z) := by
    obtain ⟨t,ht,hn⟩ := (H'.and_eventually (eventually_ge_atTop (n:ℝ))).exists
    exact ⟨t,hn,ht⟩
  choose t ht z hz hd using hf
  obtain ⟨σ,hσ,hlim⟩ := H t (tendsto_atTop_mono ht tendsto_natCast_atTop_atTop)
  obtain ⟨n,hn⟩ := (Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim K hK) ε hε).exists
  exact (hd (σ n)).not_gt (hn (z (σ n)) (hz (σ n)))

/-- At each end of the scale range there is one limiting homogeneous field and
one limiting graph, provided the old graph converges to the two-flank cone.
The statement includes locally uniform convergence of the actual gradients. -/
theorem unique_log_blowup {L : ℝ≥0} (P : GraphObstacle L) (hp : P.current 0 = 0) {e : ℝ} (he : e^2 = 1)
    {s t : ℝ} (hinit : ∀ x, Tendsto (fun τ => (logProfile P e τ).initial x) atTop (𝓝 (tangentGraph s t x))) :
    ∃ Q : GraphObstacle L, Q.initial = tangentGraph s t ∧ Q.current 0 = 0 ∧ HomogeneousQuadratic Q.u ∧
      TendstoLocallyUniformly (fun τ => (logProfile P e τ).current) Q.current atTop ∧
      TendstoLocallyUniformly (fun τ => (logProfile P e τ).u) Q.u atTop ∧
      TendstoLocallyUniformly (fun τ => fderiv ℝ (logProfile P e τ).u) (fderiv ℝ Q.u) atTop := by
  obtain ⟨a,_,hE⟩ := weiss_energy_limit P hp he hinit
  let A := (below (tangentGraph s t))ᶜ
  have hg : LipschitzWith L (tangentGraph s t) := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((hinit x).dist (hinit y)) (Eventually.of_forall (fun n => (logProfile P e n).initial_lipschitz.dist_le_mul x y))
  have cg := hg.continuous
  have hA := (isOpen_below cg).measurableSet.compl
  have cl (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) : ∃ (Q : GraphObstacle L) (σ : ℕ → ℕ), StrictMono σ ∧
      Q.initial = tangentGraph s t ∧ Q.current 0 = 0 ∧ HomogeneousQuadratic Q.u ∧ weissEnergy A Q.u = a ∧
      TendstoLocallyUniformly (fun n => (logProfile P e (τ (σ n))).current) Q.current atTop ∧
      TendstoLocallyUniformly (fun n => (logProfile P e (τ (σ n))).u) Q.u atTop ∧
      TendstoLocallyUniformly (fun n => fderiv ℝ (logProfile P e (τ (σ n))).u) (fderiv ℝ Q.u) atTop := by
    obtain ⟨Q,σ,hσ,hi,h0,hq,hu,hd⟩ := scale_cluster P hp e hinit τ hτ
    have hτ' := hτ.comp hσ.tendsto_atTop
    have homogeneous := scale_cluster_homogeneous P Q he hi hE (τ ∘ σ) hτ' hu
    have seq := weiss_values_tendsto hA (fun n => (logProfile P e (τ (σ n))).smooth) Q.smooth hu hd
    have hval : weissEnergy A Q.u = a := tendsto_nhds_unique seq.1 (hE.comp hτ')
    exact ⟨Q,σ,hσ,hi,h0,homogeneous,hval,hq,hu,hd⟩
  obtain ⟨Q,_,_,hi,h0,hH,hv,_,_,_⟩ := cl (fun n => (n:ℝ)) tendsto_natCast_atTop_atTop
  have any (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) : ∃ σ : ℕ → ℕ, StrictMono σ ∧
      TendstoLocallyUniformly (fun n => (logProfile P e (τ (σ n))).current) Q.current atTop ∧
      TendstoLocallyUniformly (fun n => (logProfile P e (τ (σ n))).u) Q.u atTop ∧
      TendstoLocallyUniformly (fun n => fderiv ℝ (logProfile P e (τ (σ n))).u) (fderiv ℝ Q.u) atTop := by
    obtain ⟨W,σ,hσ,hj,h0',hH',hv',hq,hu,hd⟩ := cl τ hτ
    obtain ⟨hw,hg⟩ := unique_stationary_field W Q hj hi hH' hH h0' h0 (hv'.trans hv.symm)
    exact ⟨σ,hσ,hg ▸ hq,hw ▸ hu,hw ▸ hd⟩
  refine ⟨Q,hi,h0,hH,local_limit_of_subsequences (fun τ hτ => ?_),local_limit_of_subsequences (fun τ hτ => ?_),local_limit_of_subsequences (fun τ hτ => ?_)⟩
  all_goals obtain ⟨σ,hσ,hq,hu,hd⟩ := any τ hτ; first | exact ⟨σ,hσ,hq⟩ | exact ⟨σ,hσ,hu⟩ | exact ⟨σ,hσ,hd⟩

end Muskat.Proof
