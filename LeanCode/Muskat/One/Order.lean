module

public import Muskat.Analysis.WeakAlgebra
public import Muskat.Analysis.Comparison
public import Muskat.Analysis.GreenIdentity
public import Muskat.One.Flow

@[expose] public section

/-! # Distributional comparison of obstacle witnesses -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

theorem current_domain_open {g₀ g : ℝ → ℝ} {t : ℝ} {w : ℂ → ℝ}
    (hw : IsObstaclePotential g₀ g t w) : IsOpen (below g) :=
  hw.2.2.1 ▸ isOpen_lt continuous_const hw.1.continuous

theorem obstacle_weakLap {g₀ g : ℝ → ℝ} {t : ℝ} {w : ℂ → ℝ}
    (hw : IsObstaclePotential g₀ g t w) (hg₀ : Continuous g₀) :
    WeakLap univ w ((below g \ below g₀).indicator fun _ => 1) :=
  (weakLap_indicator_iff ((current_domain_open hw).measurableSet.diff
    (isOpen_below hg₀).measurableSet) _).mpr hw.2.2.2.1

/-- Nested data give the correct sign of the source on the positive difference set. -/
theorem obstacle_difference_subharmonic {g₀ g k₀ k : ℝ → ℝ} {s t : ℝ} {u v : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hv : IsObstaclePotential k₀ k t v)
    (hg : Continuous g₀) (hk : Continuous k₀) (hsub : below g₀ ⊆ below k₀) :
    WeakSubharmonic {z | v z < u z} (u - v) := by
  let A := below g \ below g₀
  let B := below k \ below k₀
  let U := {z | v z < u z}
  have hU : IsOpen U := isOpen_lt hv.1.continuous hu.1.continuous
  have hA := (current_domain_open hu).measurableSet.diff (isOpen_below hg).measurableSet
  have hB := (current_domain_open hv).measurableSet.diff (isOpen_below hk).measurableSet
  have hl := ((obstacle_weakLap hu hg).sub (obstacle_weakLap hv hk)
    hu.1.continuous.locallyIntegrable hv.1.continuous.locallyIntegrable
    (continuous_const.locallyIntegrable.indicator hA) (continuous_const.locallyIntegrable.indicator hB)).mono
      (subset_univ U)
  apply hl.subharmonic
  filter_upwards [ae_restrict_mem hU.measurableSet] with z hz
  have hBA : z ∈ B → z ∈ A := fun ⟨_, hz₀⟩ =>
    ⟨(Set.ext_iff.mp hu.2.2.1 z).mp ((hv.2.1 z).trans_lt hz), fun hz' => hz₀ (hsub hz')⟩
  change 0 ≤ A.indicator (fun _ => (1 : ℝ)) z - B.indicator (fun _ => 1) z
  by_cases hb : z ∈ B
  · simp [hb, hBA hb]
  · by_cases ha : z ∈ A <;> simp [ha, hb]

/-- Flat bounds control the witness difference uniformly when the elapsed times are ordered. -/
theorem obstacle_difference_bounded {g₀ g k₀ k : ℝ → ℝ} {s t H : ℝ} {u v : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hv : IsObstaclePotential k₀ k t v)
    (hs : 0 < s) (hst : s ≤ t) (hH : ∀ x, |g₀ x| ≤ H) (hH' : ∀ x, |k₀ x| ≤ H) :
    ∃ M : ℝ, ∀ z, u z - v z ≤ M := by
  let M := s * (s / 2 + H) - t * (t / 2 - H)
  use max M (flatPotential s (-H - H))
  intro z
  have ht := hs.trans_le hst
  have hn := (abs_nonneg _).trans (hH 0)
  have h1 := (hu.2.2.2.2 H hH z).2
  have h2 := (hv.2.2.2.2 H hH' z).1
  rcases le_or_gt z.im (-H) with hy | hy
  · apply le_trans _ (le_max_left _ _)
    rw [flatPotential_of_nonpos hs.le (by linarith)] at h1
    rw [flatPotential_of_nonpos ht.le (by linarith)] at h2
    dsimp [M]
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hst) (show z.im ≤ 0 by linarith)]
  · apply le_trans _ (le_max_right _ _)
    have he := h1.trans (flatPotential_antitone hs.le (sub_le_sub_right hy.le H))
    linarith [hv.2.1 z]

/-- The witness has zero weak Laplacian throughout the initial fluid region. -/
theorem obstacle_weakLap_initial {g₀ g : ℝ → ℝ} {s : ℝ} {u : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hg₀ : Continuous g₀) : WeakLap (below g₀) u 0 := by
  intro φ hφ
  rw [((obstacle_weakLap hu hg₀).mono (subset_univ (below g₀))) φ hφ]
  apply setIntegral_congr_fun (isOpen_below hg₀).measurableSet
  intro z hz
  have hn : z ∉ below g \ below g₀ := fun h => h.2 hz
  simp [hn]

/-- The normalized functions at depth bound the discrepancy in the loading comparison. -/
theorem pressure_loading_difference_bounded {g₀ g : ℝ → ℝ} {s H : ℝ} {u p : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hp : IsPressure p (below g₀)) (hs : 0 < s)
    (hH : ∀ x, |g₀ x| ≤ H) {z : ℂ} (hz : z ∈ below g₀) : s * p z - u z ≤ 2 * s * H := by
  have he := (abs_le.mp (pressure_depth_bound hp hH hz)).2
  rcases le_or_gt z.im (-H) with h | h
  · have hl := (hu.2.2.2.2 H hH z).1
    rw [flatPotential_of_nonpos hs.le (by linarith)] at hl
    nlinarith [mul_le_mul_of_nonneg_left he hs.le, sq_nonneg s]
  · nlinarith [mul_le_mul_of_nonneg_left he hs.le,
      mul_nonneg hs.le (show 0 ≤ z.im + H by linarith), hu.2.1 z]

/-- Comparison of arbitrary witnesses with ordered initial domains and elapsed times. -/
theorem obstacle_order {g₀ g k₀ k : ℝ → ℝ} {s t H : ℝ} {u v : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hv : IsObstaclePotential k₀ k t v)
    (hg : Continuous g₀) (hk : Continuous k₀) (hsub : below g₀ ⊆ below k₀)
    (hs : 0 < s) (hst : s ≤ t) (hH : ∀ x, |g₀ x| ≤ H) (hH' : ∀ x, |k₀ x| ≤ H) : u ≤ v := by
  let U := {z | v z < u z}
  obtain ⟨M, hM⟩ := obstacle_difference_bounded hu hv hs hst hH hH'
  have hopen : IsOpen U := isOpen_lt hv.1.continuous hu.1.continuous
  have hline : ∀ z ∈ U, z.im ≤ s + H := by
    intro z hz
    have hl := (hu.2.2.2.2 H hH z).2
    have hp := (flatPotential_pos_iff hs _).mp (((hv.2.1 z).trans_lt hz).trans_le hl)
    linarith
  have hmax := halfplane_of_bounded_comparison hopen hline (fun z _ => hM z) (u := u - v)
    (fun z hz => sub_nonpos.mpr (le_of_not_gt (hopen.frontier_eq ▸ hz : z ∈ closure U \ U).2))
    (boundedHarmonicComparison_of_weakSubharmonic
      (hu.1.continuous.sub hv.1.continuous).continuousOn
      (obstacle_difference_subharmonic hu hv hg hk hsub))
  intro z
  by_contra! h
  exact h.not_ge (sub_nonpos.mp (hmax z h))

theorem obstacle_unique {g₀ g k : ℝ → ℝ} {s H : ℝ} {u v : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hv : IsObstaclePotential g₀ k s v)
    (hg : Continuous g₀) (hs : 0 < s) (hH : ∀ x, |g₀ x| ≤ H) : u = v :=
  le_antisymm (obstacle_order hu hv hg hg Subset.rfl hs le_rfl hH hH)
    (obstacle_order hv hu hg hg Subset.rfl hs le_rfl hH hH)

/-- The initial pressure loads every positive-time obstacle witness. -/
theorem pressure_loading {g₀ g : ℝ → ℝ} {s H : ℝ} {u p : ℂ → ℝ}
    (hu : IsObstaclePotential g₀ g s u) (hp : IsPressure p (below g₀)) (hg : Continuous g₀)
    (hs : 0 < s) (hH : ∀ x, |g₀ x| ≤ H) (z : ℂ) : s * p z ≤ u z := by
  let D := below g₀
  let d : ℂ → ℝ := s • p - u
  have hD : IsOpen D := isOpen_below hg
  have hc : Continuous d := (hp.1.const_smul s).sub hu.1.continuous
  have hb : ∀ x ∈ frontier D, d x ≤ 0 := by
    intro x hx
    change s * p x - u x ≤ 0
    rw [hp.2.2.2.1 x (hD.frontier_eq ▸ hx : x ∈ closure D \ D).2, mul_zero, zero_sub]
    exact neg_nonpos.mpr (hu.2.1 x)
  have hdiff : WeakLap D d 0 := by
    have hu' := obstacle_weakLap_initial hu hg
    have hp' : WeakLap D (s • p) 0 := by simpa using (weakLap_zero_of_harmonic hD hp.2.1).smul s
    simpa [d] using hp'.sub hu' (hp.1.const_smul s).locallyIntegrable hu.1.continuous.locallyIntegrable
      (continuous_const (y := (0 : ℝ))).locallyIntegrable (continuous_const (y := (0 : ℝ))).locallyIntegrable
  have hmax := halfplane_of_bounded_comparison hD (fun x hx =>
    (show x.im < g₀ x.re from hx).le.trans (abs_le.mp (hH x.re)).2) (M := max 0 (2*s*H))
    (fun x hx => by
      by_cases hi : x ∈ D
      · exact (pressure_loading_difference_bounded hu hp hs hH hi).trans (le_max_right _ _)
      · exact (hb x (hD.frontier_eq ▸ ⟨hx, hi⟩)).trans (le_max_left _ _)) hb
    (boundedHarmonicComparison_of_weakSubharmonic hc.continuousOn (hdiff.subharmonic (Eventually.of_forall fun _ => le_rfl)))
  by_cases hz : z ∈ D
  · exact sub_nonpos.mp (hmax z hz)
  · rw [hp.2.2.2.1 z hz, mul_zero]
    exact hu.2.1 z

/-- Both the initial region and every earlier positive-time region are nested in the later fluid. -/
theorem graph_mono (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    S.f s x ≤ S.f t x := by
  obtain ⟨L, hL⟩ := S.lipschitz
  obtain ⟨H, hH⟩ := S.bounded
  rcases hst.eq_or_lt with rfl | hst
  · exact le_rfl
  have ht := hs.trans_lt hst
  by_contra! h
  let z : ℂ := ⟨x, S.f t x⟩
  have hnot : ¬ 0 < witness S t z := fun hp => (lt_irrefl (S.f t x)) ((witness_pos_iff S ht z).mp hp)
  rcases hs.eq_or_lt with rfl | hs
  · have hh := pressure_loading (witness_spec S ht) (S.pressure 0 le_rfl) hL.continuous ht hH z
    exact hnot ((mul_pos ht ((S.pressure 0 le_rfl).2.2.1 z h)).trans_le hh)
  · have hh := obstacle_order (witness_spec S hs) (witness_spec S ht) hL.continuous hL.continuous
      Subset.rfl hs hst.le hH hH z
    exact hnot (((witness_pos_iff S hs z).mpr h).trans_le hh)

/-- At every time strictly before release the graph is still pinned to the initial apex. -/
theorem contact_before_release (S : OneFluid) {t x : ℝ} (ht : 0 ≤ t) (hT : t < S.releaseTime x) :
    S.f t x = S.f 0 x := le_antisymm (height_le_initial_before_release S ht hT) (graph_mono S le_rfl ht x)

/-- All times strictly beyond the infimum are release events. -/
theorem strict_lift_after_release (S : OneFluid) {t x : ℝ} (hT : S.releaseTime x < t) :
    S.f 0 x < S.f t x := by
  obtain ⟨s, ⟨hs, hl⟩, hst⟩ := exists_release_lt S hT
  exact hl.trans_le (graph_mono S hs.le hst.le x)

end Muskat.Proof
