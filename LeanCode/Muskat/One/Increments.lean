module

public import Muskat.One.Order

@[expose] public section

/-! # Pressure increments and the release endpoint -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

theorem witness_continuous (S : OneFluid) (t : ℝ) : Continuous (witness S t) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [witness_of_nonpos S ht]
    exact continuous_const
  · exact (witness_spec S ht).1.continuous

theorem height_abs_bound (S : OneFluid) {H t : ℝ} (hH : ∀ x, |S.f 0 x| ≤ H) (ht : 0 ≤ t)
    (x : ℝ) : |S.f t x| ≤ H + t := by
  obtain ⟨hl,hu⟩ := height_flat_bounds S ht hH x
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem fluid_region_subset (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    below (S.f s) ⊆ below (S.f t) := fun z hz => lt_of_lt_of_le hz (graph_mono S hs hst z.re)

theorem witness_mono (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    witness S s ≤ witness S t := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [witness_of_nonpos S le_rfl]
    exact fun z => witness_nonneg S t z
  · obtain ⟨H, hH⟩ := S.bounded
    obtain ⟨L, hL⟩ := S.lipschitz
    exact obstacle_order (witness_spec S hs) (witness_spec S (hs.trans_le hst))
      hL.continuous hL.continuous Subset.rfl hs hst hH hH

theorem pressure_mono (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : S.p s ≤ S.p t := by
  obtain ⟨H, hH⟩ := S.bounded
  exact pressure_order (S.pressure s hs) (S.pressure t (hs.trans hst)) (fluid_region_subset S hs hst)
    (fun z hz => (le_of_lt (show z.im < S.f s z.re from hz)).trans (height_flat_bounds S hs hH z.re).2)

/-- The spatial profile at infinity used for cancellation between different times. -/
def depth (z : ℂ) : ℝ := max 0 (-z.im)

theorem witness_profile_bound (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, ∀ z, |witness S t z - t * depth z| ≤ C := by
  rcases ht.eq_or_lt with rfl | ht
  · exact ⟨0, by simp⟩
  obtain ⟨H, hH⟩ := S.bounded
  have hn := (abs_nonneg _).trans (hH 0)
  use max (t * H + t ^ 2 / 2) (max (t * H) (flatPotential t (-H - H)))
  intro z
  rcases le_or_gt z.im (-H) with hy | hy
  · apply le_trans _ (le_max_left _ _)
    rw [depth, max_eq_right (by linarith : 0 ≤ -z.im), mul_neg, sub_neg_eq_add]
    obtain ⟨h1,h2⟩ := abs_le.mp (witness_depth_bound S ht hH hy)
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg t], by linarith⟩
  · apply le_trans _ (le_max_right _ _)
    have hb := witness_strip_bound S ht hH hy.le
    have hb' : t * depth z ≤ t * H := mul_le_mul_of_nonneg_left (max_le hn (by linarith)) ht.le
    have h₀ : 0 ≤ t * depth z := mul_nonneg ht.le (le_max_left _ _)
    have h₁ := witness_nonneg S t z
    exact abs_le.mpr ⟨by linarith [le_max_left (t*H) (flatPotential t (-H-H))],
      by linarith [le_max_right (t*H) (flatPotential t (-H-H))]⟩

theorem witness_flat_remainder (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, ∀ z, |witness S t z - t * max 0 (-z.im)| ≤ C := witness_profile_bound S ht

theorem pressure_profile_bound (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) :
    ∃ C : ℝ, ∀ z, |S.p t z - depth z| ≤ C := by
  obtain ⟨H, hH⟩ := S.bounded
  let C := H + t
  have hn : 0 ≤ C := add_nonneg ((abs_nonneg _).trans (hH 0)) ht
  refine ⟨C, fun z => ?_⟩
  obtain ⟨h1,h2⟩ := pressure_flat_bounds (S.pressure t ht) (height_abs_bound S hH ht) z
  have he (k : ℝ) : |max 0 (k - z.im) - depth z| ≤ |k| := by
    unfold depth
    rw [max_comm 0 (k-z.im), max_comm 0 (-z.im)]
    simpa using abs_max_sub_max_le_abs (k - z.im) (-z.im) 0
  have hl := (abs_le.mp (he (-C))).1
  have hu := (abs_le.mp (he C)).2
  rw [abs_neg, abs_of_nonneg hn] at hl
  rw [abs_of_nonneg hn] at hu
  change max 0 (-C-z.im) ≤ _ at h1
  change _ ≤ max 0 (C-z.im) at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Global cancellation of the linear tails of a potential increment and pressure. -/
theorem increment_discrepancy_bounded (S : OneFluid) {s t a : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ha : 0 ≤ a) : ∃ C : ℝ, ∀ z,
    |witness S t z - witness S s z - (t - s) * S.p a z| ≤ C := by
  obtain ⟨Ct, hCt⟩ := witness_profile_bound S (hs.trans hst)
  obtain ⟨Cs, hCs⟩ := witness_profile_bound S hs
  obtain ⟨Ca, hCa⟩ := pressure_profile_bound S ha
  use Ct + Cs + (t - s) * Ca
  intro z
  have h := abs_le.mp (hCa z)
  have h1 := mul_le_mul_of_nonneg_left h.1 (sub_nonneg.mpr hst)
  have h2 := mul_le_mul_of_nonneg_left h.2 (sub_nonneg.mpr hst)
  obtain ⟨lt',ut'⟩ := abs_le.mp (hCt z)
  obtain ⟨ls,us⟩ := abs_le.mp (hCs z)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem witness_weak (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) :
    WeakLap univ (witness S t) ((below (S.f t) \ below (S.f 0)).indicator fun _ => 1) := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [WeakLap]
  · exact (weakLap_indicator_iff
      ((pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
        (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet) _).mpr (witness_spec S ht).2.2.2.1

/-- The initial source cancels in a witness increment, including when `s = 0`. -/
theorem increment_weakLap (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    WeakLap univ (witness S t - witness S s) ((below (S.f t) \ below (S.f s)).indicator fun _ => 1) := by
  let D (a : ℝ) := below (S.f a)
  have hloc {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : LocallyIntegrable ((D a \ D b).indicator fun _ => (1 : ℝ)) :=
    continuous_const.locallyIntegrable.indicator ((pressure_domain_isOpen (S.pressure a ha)).measurableSet.diff
      (pressure_domain_isOpen (S.pressure b hb)).measurableSet)
  have hd := (witness_weak S (hs.trans hst)).sub (witness_weak S hs)
    (witness_continuous S t).locallyIntegrable (witness_continuous S s).locallyIntegrable
    (hloc (hs.trans hst) le_rfl) (hloc hs le_rfl)
  convert hd using 1
  funext z
  have h0 := @fluid_region_subset S 0 s le_rfl hs z
  have h1 := @fluid_region_subset S s t hs hst z
  by_cases ht : z ∈ below (S.f t) <;> by_cases hs' : z ∈ below (S.f s) <;>
    by_cases hz : z ∈ below (S.f 0) <;> simp_all

/-- Each increment is trapped between the pressure loads from its two endpoint times. -/
theorem pressure_increment_bounds (S : OneFluid) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (z : ℂ) :
    (t-s) * S.p s z ≤ witness S t z - witness S s z ∧
      witness S t z - witness S s z ≤ (t-s) * S.p t z := by
  let D (a : ℝ) := below (S.f a)
  let d := witness S t - witness S s
  let χ := (D t \ D s).indicator (fun _ => (1 : ℝ))
  have ht := hs.trans_lt hst
  have O (a : ℝ) (ha : 0 ≤ a) : IsOpen (D a) := pressure_domain_isOpen (S.pressure a ha)
  obtain ⟨H, hH⟩ := S.bounded
  have line {a : ℝ} (ha : 0 ≤ a) : ∀ w ∈ D a, w.im ≤ a + H := fun w hw =>
    (le_of_lt (show w.im < S.f a w.re from hw)).trans (height_flat_bounds S ha hH w.re).2
  have hχ : LocallyIntegrable χ := continuous_const.locallyIntegrable.indicator
    ((O _ ht.le).measurableSet.diff (O _ hs).measurableSet)
  have cd : Continuous d := (witness_continuous S t).sub (witness_continuous S s)
  have cp {a : ℝ} (ha : 0 ≤ a) : Continuous ((t-s) • S.p a) := (S.pressure a ha).1.const_smul _
  have wl {a : ℝ} (ha : 0 ≤ a) : WeakLap (D a) ((t-s) • S.p a) 0 := by
    simpa using (weakLap_zero_of_harmonic (O _ ha) (S.pressure a ha).2.1).smul (t-s)
  have wd : WeakLap univ d χ := increment_weakLap S hs hst.le
  have hχs : ∀ w ∈ D s, χ w = 0 := fun w hw => by simp [χ, hw]
  have wd' (a : ℝ) := wd.mono (subset_univ (D a))
  have hnon (w : ℂ) : 0 ≤ d w := sub_nonneg.mpr (witness_mono S hs hst.le w)
  have hfr {a : ℝ} (ha : 0 ≤ a) {w : ℂ} (hw : w ∈ frontier (D a)) : w ∉ D a :=
    ((O _ ha).frontier_eq ▸ hw : w ∈ closure (D a) \ D a).2
  constructor
  · let f := (t-s) • S.p s - d
    have hl := (wl hs).sub (wd' s) (cp hs).locallyIntegrable cd.locallyIntegrable
      (continuous_const (y := (0 : ℝ))).locallyIntegrable hχ
    have hsub : WeakSubharmonic (D s) f := by
      apply hl.subharmonic
      filter_upwards [ae_restrict_mem (O s hs).measurableSet] with w hw
      simp [hχs w hw]
    obtain ⟨M, hM⟩ := increment_discrepancy_bounded S hs hst.le hs
    have bound (w : ℂ) : f w ≤ M := by
      have hh := (abs_le.mp (hM w)).1
      change (t-s) * S.p s w - (witness S t w - witness S s w) ≤ M
      linarith
    have extf (w : ℂ) (hw : w ∉ D s) : f w ≤ 0 := by
      change (t-s) * S.p s w - d w ≤ 0
      rw [(S.pressure s hs).2.2.2.1 w hw, mul_zero, zero_sub]
      exact neg_nonpos.mpr (hnon w)
    have he : f z ≤ 0 := by
      by_cases hz : z ∈ D s
      · exact weak_halfplane_maximum (O _ hs) (line hs) (fun w _ => bound w)
          ((cp hs).sub cd).continuousOn hsub (fun w hw => extf w (hfr hs hw)) z hz
      · exact extf z hz
    exact sub_nonpos.mp he
  · let f := d - (t-s) • S.p t
    have hl := (wd' t).sub (wl ht.le) cd.locallyIntegrable (cp ht.le).locallyIntegrable hχ
      (continuous_const (y := (0 : ℝ))).locallyIntegrable
    have hsub : WeakSubharmonic (D t) f := by
      apply hl.subharmonic
      filter_upwards with w
      by_cases hw : w ∈ D t \ D s <;> simp [χ, hw]
    obtain ⟨M, hM⟩ := increment_discrepancy_bounded S hs hst.le ht.le
    have extf (w : ℂ) (hw : w ∉ D t) : f w ≤ 0 := by
      have hw0 := le_of_not_gt (fun hp => hw ((witness_pos_iff S ht w).mp hp))
      change witness S t w - witness S s w - (t-s) * S.p t w ≤ 0
      rw [(S.pressure t ht.le).2.2.2.1 w hw, mul_zero, sub_zero]
      linarith [witness_nonneg S s w]
    have he : f z ≤ 0 := by
      by_cases hz : z ∈ D t
      · exact weak_halfplane_maximum (O _ ht.le) (line ht.le)
          (fun w _ => (abs_le.mp (hM w)).2) (cd.sub (cp ht.le)).continuousOn hsub
          (fun w hw => extf w (hfr ht.le hw)) z hz
      · exact extf z hz
    exact sub_nonpos.mp he

/-- The nonnegative defect from the initial pressure load is bounded on the entire
plane, and vanishes on the whole exterior of the current fluid. -/
theorem loading_defect (S : OneFluid) {t : ℝ} (ht : 0 < t) :
    (∃ M : ℝ, ∀ z, 0 ≤ witness S t z - t * S.p 0 z ∧ witness S t z - t * S.p 0 z ≤ M) ∧
      ∀ z ∉ below (S.f t), witness S t z - t * S.p 0 z = 0 := by
  obtain ⟨M, hM⟩ := increment_discrepancy_bounded S (s := 0) le_rfl ht.le (a := 0) le_rfl
  constructor
  · refine ⟨M, fun z => ⟨?_, ?_⟩⟩
    · have h := (pressure_increment_bounds S (s := 0) le_rfl ht z).1
      simpa using sub_nonneg.mpr h
    · simpa using (abs_le.mp (hM z)).2
  · intro z hz
    have h₀ : z ∉ below (S.f 0) := fun h => hz (fluid_region_subset S le_rfl ht.le h)
    have he := le_antisymm (le_of_not_gt fun h => hz ((witness_pos_iff S ht z).mp h)) (witness_nonneg S t z)
    rw [he, (S.pressure 0 le_rfl).2.2.2.1 z h₀, mul_zero, sub_zero]

/-- The selected obstacle witness still vanishes at the apex at the release time. -/
theorem witness_zero_at_release (S : OneFluid) (x : ℝ) :
    witness S (S.releaseTime x) (apex (S.f 0) x) = 0 := by
  let T := S.releaseTime x
  let c := apex (S.f 0) x
  have hT : 0 ≤ T := releaseTime_nonneg S x
  rcases hT.eq_or_lt with hT | hT
  · simp [← hT, T] at *
  · apply le_antisymm _ (witness_nonneg S _ _)
    have he : Tendsto (fun s : ℝ => (T-s) * S.p T c) (𝓝[<] T) (𝓝 0) := by
      simpa [T, Pi.sub_def, Pi.mul_def] using (((continuous_const.sub continuous_id).mul continuous_const :
        Continuous (fun s : ℝ => (T-s) * S.p T c)).continuousAt.tendsto.mono_left
          (nhdsWithin_le_nhds : 𝓝[<] T ≤ 𝓝 T))
    apply ge_of_tendsto he
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hT)] with s hst hs
    have hb := (pressure_increment_bounds S (le_of_lt (show 0 < s from hs)) (show s < T from hst) c).2
    simpa [c, witness_zero_before_release S (show s < S.releaseTime x from hst)] using hb

/-- The closed contact interval and the open strictly released interval at a fixed point. -/
theorem release_interval (S : OneFluid) {t x : ℝ} (ht : 0 ≤ t) :
    (t ≤ S.releaseTime x ↔ S.f t x = S.f 0 x) ∧
      (S.f t x = S.f 0 x ↔ witness S t (apex (S.f 0) x) = 0) := by
  have h0 := graph_mono S le_rfl ht x
  rcases ht.eq_or_lt with rfl | ht
  · simp [releaseTime_nonneg]
  have he : S.f t x = S.f 0 x ↔ witness S t (apex (S.f 0) x) = 0 := by
    have H := witness_pos_iff S ht (apex (S.f 0) x)
    change (0 < witness S t (apex (S.f 0) x) ↔ S.f 0 x < S.f t x) at H
    constructor
    · intro hg
      apply le_antisymm _ (witness_nonneg S t _)
      exact le_of_not_gt fun hw => (H.mp hw).ne hg.symm
    · intro hw
      apply le_antisymm _ h0
      exact le_of_not_gt fun hg => (H.mpr hg).ne' hw
  refine ⟨⟨fun h => ?_, fun h => le_of_not_gt (fun hl => (strict_lift_after_release S hl).ne h.symm)⟩, he⟩
  rcases h.lt_or_eq with hl | rfl
  · exact contact_before_release S ht.le hl
  · exact he.mpr (witness_zero_at_release S x)

/-- The monotone endpoint pressure bounds identify the selected witness with the public time integral. -/
theorem witness_eq_potential (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) (z : ℂ) :
    witness S t z = potential S.p t z := by
  let p (s : ℝ) := S.p s z
  let w (s : ℝ) := witness S s z
  let A (s : ℝ) := ∫ a in 0..s, p a
  have hi {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : IntervalIntegrable p volume a b := by
    apply MonotoneOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact fun x hx y _ hxy => pressure_mono S (ha.trans hx.1) hxy z
  have step {a : ℝ} (ha : 0 ≤ a) {h : ℝ} (hh : 0 < h) :
      |(w (a+h) - A (a+h)) - (w a - A a)| ≤ h * (p (a+h) - p a) := by
    have hab : a < a+h := by linarith
    have hb := pressure_increment_bounds S ha hab z
    change (a+h-a) * p a ≤ w (a+h) - w a ∧ w (a+h) - w a ≤ (a+h-a) * p (a+h) at hb
    have hi' := hi ha hab.le
    have hLow := intervalIntegral.integral_mono_on hab.le (f := fun _ => p a) intervalIntegrable_const hi'
      (fun x hx => pressure_mono S ha hx.1 z)
    have hHigh := intervalIntegral.integral_mono_on hab.le hi' (g := fun _ => p (a+h)) intervalIntegrable_const
      (fun x hx => pressure_mono S (ha.trans hx.1) hx.2 z)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hLow hHigh
    have hsum : A a + (∫ x in a..a+h, p x) = A (a+h) :=
      intervalIntegral.integral_add_adjacent_intervals (hi le_rfl ha) hi'
    exact abs_le.mpr ⟨by linarith [hb.1], by linarith [hb.2]⟩
  have sums (h : ℝ) (hh : 0 < h) (n : ℕ) : |w (n*h) - A (n*h)| ≤ h * (p (n*h) - p 0) := by
    induction n with
    | zero => simp [w, A]
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      have hstep := step (a := (n : ℝ)*h) (by positivity) hh
      have H := abs_sub_le (w (n*h+h) - A (n*h+h)) (w (n*h) - A (n*h)) 0
      simp only [sub_zero] at H
      linarith
  rcases ht.eq_or_lt with rfl | ht
  · simp [potential]
  suffices hh : |w t - A t| ≤ 0 by exact sub_eq_zero.mp (abs_nonpos_iff.mp hh)
  have he := (tendsto_const_div_atTop_nhds_zero_nat t).mul_const (p t - p 0)
  apply ge_of_tendsto (by simpa only [zero_mul] using he)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := sums (t / n) (div_pos ht hn') n
  rwa [mul_div_cancel₀ _ (ne_of_gt hn')] at h

/-- The integral identity holds for every normalized witness at the supplied time. -/
theorem obstacle_eq_potential (S : OneFluid) {t : ℝ} (ht : 0 < t)
    {w : ℂ → ℝ} (hw : IsObstaclePotential (S.f 0) (S.f t) t w) (z : ℂ) : w z = potential S.p t z := by
  obtain ⟨H, hH⟩ := S.bounded
  obtain ⟨L, hL⟩ := S.lipschitz
  rw [obstacle_unique hw (witness_spec S ht) hL.continuous ht hH]
  exact witness_eq_potential S ht.le z

end Muskat.Proof
