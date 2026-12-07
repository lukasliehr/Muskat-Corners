module

public import Muskat.Analysis.Halfplane

@[expose] public section

/-! # Obstacle witnesses, flat barriers and strict release -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

namespace Muskat.Proof

/-- The selected obstacle solution at positive time, with its zero initial value. -/
def witness (S : OneFluid) (t : ℝ) : ℂ → ℝ :=
  if h : 0 < t then (S.evolution t h).choose else 0

theorem witness_spec (S : OneFluid) {t : ℝ} (ht : 0 < t) :
    IsObstaclePotential (S.f 0) (S.f t) t (witness S t) := by
  simpa [witness, ht] using (S.evolution t ht).choose_spec

@[simp] theorem witness_of_nonpos (S : OneFluid) {t : ℝ} (ht : t ≤ 0) :
    witness S t = 0 := by simp [witness, not_lt.mpr ht]

theorem witness_nonneg (S : OneFluid) (t : ℝ) (z : ℂ) : 0 ≤ witness S t z := by
  rcases le_or_gt t 0 with ht | ht
  · simp [witness_of_nonpos S ht]
  · exact (witness_spec S ht).2.1 z

theorem witness_pos_iff (S : OneFluid) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    0 < witness S t z ↔ z.im < S.f t z.re :=
  Set.ext_iff.mp (witness_spec S ht).2.2.1 z

theorem witness_flat_bounds (S : OneFluid) {t H : ℝ} (ht : 0 < t)
    (hH : ∀ x, |S.f 0 x| ≤ H) (z : ℂ) :
    flatPotential t (z.im + H) ≤ witness S t z ∧
      witness S t z ≤ flatPotential t (z.im - H) :=
  (witness_spec S ht).2.2.2.2 H hH z

theorem integral_sub_height (a b Y : ℝ) :
    (∫ s in a..b, s - Y) = (b ^ 2 - a ^ 2) / 2 - (b - a) * Y := by
  rw [intervalIntegral.integral_sub (f := fun s : ℝ => s) (g := fun _ => Y)
    (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_id, intervalIntegral.integral_const]
  simp

/-- The flat potential at and below the initial line. -/
theorem flatPotential_of_nonpos {t Y : ℝ} (ht : 0 ≤ t) (hY : Y ≤ 0) :
    flatPotential t Y = t * (t / 2 - Y) := by
  calc
    flatPotential t Y = ∫ s in 0..t, s - Y := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro s hs
      exact max_eq_right (sub_nonneg.mpr (hY.trans hs.1.le))
    _ = _ := by rw [integral_sub_height]; ring

/-- The flat potential on the dry side of the final line. -/
theorem flatPotential_of_le {t Y : ℝ} (ht : 0 ≤ t) (hY : t ≤ Y) :
    flatPotential t Y = 0 := by
  calc
    flatPotential t Y = ∫ _s in 0..t, (0 : ℝ) := by
      apply intervalIntegral.integral_congr_Ioo_of_le ht
      intro s hs
      exact max_eq_left (sub_nonpos.mpr (hs.2.le.trans hY))
    _ = _ := by simp

/-- The flat potential on the swept strip. -/
theorem flatPotential_of_mem {t Y : ℝ} (hY : 0 ≤ Y) (hYt : Y ≤ t) :
    flatPotential t Y = (t - Y) ^ 2 / 2 := by
  have hc : Continuous (fun s : ℝ => max 0 (s - Y)) :=
    continuous_const.max (continuous_id.sub continuous_const)
  calc
    flatPotential t Y = flatPotential Y Y + ∫ s in Y..t, max 0 (s - Y) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable 0 Y) (hc.intervalIntegrable Y t)).symm
    _ = ∫ s in Y..t, s - Y := by
      rw [flatPotential_of_le hY le_rfl, zero_add]
      apply intervalIntegral.integral_congr_Ioo_of_le hYt
      intro s hs
      exact max_eq_right (sub_nonneg.mpr hs.1.le)
    _ = _ := by rw [integral_sub_height]; ring

theorem flatPotential_pos_iff {t : ℝ} (ht : 0 < t) (Y : ℝ) :
    0 < flatPotential t Y ↔ Y < t := by
  rcases le_or_gt t Y with h | h
  · simp [flatPotential_of_le ht.le h, not_lt.mpr h]
  · simp only [h, iff_true]
    rcases le_or_gt Y 0 with hY | hY
    · rw [flatPotential_of_nonpos ht.le hY]
      exact mul_pos ht (by linarith)
    · rw [flatPotential_of_mem hY.le h.le]
      exact div_pos (pow_pos (sub_pos.mpr h) _) (by norm_num)

theorem flatPotential_antitone {t : ℝ} (ht : 0 ≤ t) : Antitone (flatPotential t) := by
  intro a b hab
  apply intervalIntegral.integral_mono ht
  · exact (continuous_const.max (continuous_id.sub continuous_const)).intervalIntegrable _ _
  · exact (continuous_const.max (continuous_id.sub continuous_const)).intervalIntegrable _ _
  · intro s
    exact max_le_max_left _ (sub_le_sub_left hab _)

/-- Both horizontal flat barriers bound each graph height at every nonnegative time. -/
theorem height_flat_bounds (S : OneFluid) {t H : ℝ} (ht : 0 ≤ t)
    (hH : ∀ x, |S.f 0 x| ≤ H) (x : ℝ) :
    t - H ≤ S.f t x ∧ S.f t x ≤ t + H := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa using abs_le.mp (hH x)
  constructor
  · by_contra! h
    let z : ℂ := ⟨x, S.f t x⟩
    have hp : 0 < flatPotential t (z.im + H) :=
      (flatPotential_pos_iff ht _).mpr (by change S.f t x + H < t; linarith)
    exact (lt_irrefl (S.f t x)) <| (witness_pos_iff S ht z).mp
      (hp.trans_le (witness_flat_bounds S ht hH z).1)
  · by_contra! h
    let z : ℂ := ⟨x, t + H⟩
    have hp := (witness_pos_iff S ht z).mpr h
    have hb := (witness_flat_bounds S ht hH z).2
    have he : z.im - H = t := by change t + H - H = t; ring
    rw [he, flatPotential_of_le ht.le le_rfl] at hb
    exact hp.not_ge hb

theorem witness_zero_above (S : OneFluid) {t H : ℝ} (ht : 0 < t)
    (hH : ∀ x, |S.f 0 x| ≤ H) {z : ℂ} (hz : t + H ≤ z.im) : witness S t z = 0 := by
  have hb := (witness_flat_bounds S ht hH z).2
  rw [flatPotential_of_le ht.le (by linarith)] at hb
  exact le_antisymm hb (witness_nonneg S t z)

/-- A uniform strip bound that works on the whole half-plane above `a`. -/
theorem witness_strip_bound (S : OneFluid) {t H : ℝ} (ht : 0 < t)
    (hH : ∀ x, |S.f 0 x| ≤ H) {a : ℝ} {z : ℂ} (hz : a ≤ z.im) :
    witness S t z ≤ flatPotential t (a - H) :=
  (witness_flat_bounds S ht hH z).2.trans (flatPotential_antitone ht.le (sub_le_sub_right hz H))

/-- Below both shifted initial lines the remainder from `-tY+t²/2` is at most `tH`. -/
theorem witness_depth_bound (S : OneFluid) {t H : ℝ} (ht : 0 < t)
    (hH : ∀ x, |S.f 0 x| ≤ H) {z : ℂ} (hz : z.im ≤ -H) :
    |witness S t z + t * z.im - t ^ 2 / 2| ≤ t * H := by
  have hH' : 0 ≤ H := (abs_nonneg _).trans (hH 0)
  obtain ⟨hl,hu⟩ := witness_flat_bounds S ht hH z
  rw [flatPotential_of_nonpos ht.le (by linarith)] at hl hu
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Every time after the lower flat barrier passes the initial apex is a strict release. -/
theorem strict_lift_of_height_bound (S : OneFluid) {H : ℝ} (hH : ∀ x, |S.f 0 x| ≤ H)
    (x : ℝ) {t : ℝ} (ht : S.f 0 x + H < t) : 0 < t ∧ S.f 0 x < S.f t x := by
  have h0 := (abs_le.mp (hH x)).1
  have ht' : 0 < t := by linarith
  refine ⟨ht', ?_⟩
  have := (height_flat_bounds S ht'.le hH x).1
  linarith

theorem release_nonempty (S : OneFluid) (x : ℝ) :
    {t : ℝ | 0 < t ∧ S.f 0 x < S.f t x}.Nonempty := by
  obtain ⟨H, hH⟩ := S.bounded
  exact ⟨S.f 0 x + H + 1, strict_lift_of_height_bound S hH x (by linarith)⟩

theorem release_bddBelow (S : OneFluid) (x : ℝ) :
    BddBelow {t : ℝ | 0 < t ∧ S.f 0 x < S.f t x} := ⟨0, fun _ ht => ht.1.le⟩

theorem releaseTime_nonneg (S : OneFluid) (x : ℝ) : 0 ≤ S.releaseTime x :=
  le_csInf (release_nonempty S x) (fun _ ht => ht.1.le)

theorem releaseTime_le_of_lift (S : OneFluid) {t x : ℝ} (ht : 0 < t)
    (hl : S.f 0 x < S.f t x) : S.releaseTime x ≤ t :=
  csInf_le (release_bddBelow S x) ⟨ht, hl⟩

theorem exists_release_lt (S : OneFluid) {s x : ℝ} (hs : S.releaseTime x < s) :
    ∃ t, (0 < t ∧ S.f 0 x < S.f t x) ∧ t < s := by
  exact exists_lt_of_csInf_lt (release_nonempty S x) hs

theorem releaseTime_le_height_add_bound (S : OneFluid) {H : ℝ}
    (hH : ∀ x, |S.f 0 x| ≤ H) (x : ℝ) : S.releaseTime x ≤ S.f 0 x + H := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro t ht
  obtain ⟨ht', hl⟩ := strict_lift_of_height_bound S hH x ht
  exact releaseTime_le_of_lift S ht' hl

theorem height_le_initial_before_release (S : OneFluid) {t x : ℝ}
    (ht : 0 ≤ t) (hT : t < S.releaseTime x) : S.f t x ≤ S.f 0 x := by
  rcases ht.eq_or_lt with rfl | ht
  · exact le_rfl
  · exact le_of_not_gt fun h => hT.not_ge (releaseTime_le_of_lift S ht h)

theorem witness_zero_before_release (S : OneFluid) {t x : ℝ}
    (hT : t < S.releaseTime x) : witness S t (apex (S.f 0) x) = 0 := by
  rcases le_or_gt t 0 with ht | ht
  · simp [witness_of_nonpos S ht]
  · apply le_antisymm _ (witness_nonneg S t _)
    exact le_of_not_gt fun hp => (height_le_initial_before_release S ht.le hT).not_gt
      ((witness_pos_iff S ht _).mp hp)

/-- A normalized pressure determines its entire open fluid region by positivity. -/
theorem pressure_pos_iff_mem {p : ℂ → ℝ} {D : Set ℂ} (hp : IsPressure p D) (z : ℂ) :
    0 < p z ↔ z ∈ D := by
  refine ⟨fun h => ?_, hp.2.2.1 z⟩
  by_contra hz
  exact h.ne' (hp.2.2.2.1 z hz)

theorem pressure_domain_isOpen {p : ℂ → ℝ} {D : Set ℂ} (hp : IsPressure p D) : IsOpen D := by
  have he : {z | 0 < p z} = D := Set.ext (pressure_pos_iff_mem hp)
  exact he ▸ isOpen_lt continuous_const hp.1

theorem pressure_nonneg {p : ℂ → ℝ} {D : Set ℂ} (hp : IsPressure p D) (z : ℂ) : 0 ≤ p z := by
  by_cases hz : z ∈ D
  · exact (hp.2.2.1 z hz).le
  · exact (hp.2.2.2.1 z hz).ge

/-- The normalized pressures of nested fluid regions are ordered on the entire plane. -/
theorem pressure_order {p q : ℂ → ℝ} {D E : Set ℂ} {Y : ℝ}
    (hp : IsPressure p D) (hq : IsPressure q E) (hDE : D ⊆ E)
    (hY : ∀ z ∈ D, z.im ≤ Y) : p ≤ q := by
  obtain ⟨M, hM⟩ := hp.2.2.2.2
  obtain ⟨N, hN⟩ := hq.2.2.2.2
  have hD := pressure_domain_isOpen hp
  have hle : ∀ z ∈ D, (p - q) z ≤ 0 := by
    refine halfplane_harmonic_nonpos hD hY (M := M + N) ?_ (hp.1.sub hq.1).continuousOn
      (hp.2.1.sub (hq.2.1.mono hDE)) ?_
    · intro z hz
      have hpz := (abs_le.mp (hM z hz)).2
      have hqz := (abs_le.mp (hN z (hDE hz))).1
      change p z - q z ≤ M + N
      linarith
    · intro z hz
      have hnot := (hD.frontier_eq ▸ hz : z ∈ closure D \ D).2
      change p z - q z ≤ 0
      rw [hp.2.2.2.1 z hnot, zero_sub]
      exact neg_nonpos.mpr (pressure_nonneg hq z)
  intro z
  by_cases hz : z ∈ D
  · exact sub_nonpos.mp (hle z hz)
  · rw [hp.2.2.2.1 z hz]
    exact pressure_nonneg hq z

theorem pressure_unique {p q : ℂ → ℝ} {D : Set ℂ} {Y : ℝ}
    (hp : IsPressure p D) (hq : IsPressure q D) (hY : ∀ z ∈ D, z.im ≤ Y) : p = q :=
  le_antisymm (pressure_order hp hq Subset.rfl hY) (pressure_order hq hp Subset.rfl hY)

/-- The pressure in a horizontal half-plane extended continuously by zero. -/
theorem flat_isPressure (k : ℝ) :
    IsPressure (fun z : ℂ => max 0 (k - z.im)) (below (fun _ => k)) := by
  have hU : IsOpen (below (fun _ => k)) := isOpen_lt Complex.continuous_im continuous_const
  refine ⟨continuous_const.max (continuous_const.sub Complex.continuous_im), ?_, ?_, ?_, ?_⟩
  · intro z hz
    have he : (fun w : ℂ => max 0 (k - w.im)) =ᶠ[𝓝 z] (fun w => k - w.im) := by
      filter_upwards [hU.mem_nhds hz] with w hw using max_eq_right (sub_nonneg.mpr (le_of_lt hw))
    exact (harmonicAt_congr_nhds he).mpr <| (harmonicAt_const k).sub
      (show AnalyticAt ℂ (fun w : ℂ => w) z by fun_prop).harmonicAt_im
  · intro z hz
    exact (sub_pos.mpr hz).trans_le (le_max_right _ _)
  · intro z hz
    exact max_eq_left (sub_nonpos.mpr (le_of_not_gt hz))
  · refine ⟨|k|, fun z hz => ?_⟩
    change |max 0 (k - z.im) + z.im| ≤ |k|
    rw [max_eq_right (sub_nonneg.mpr (show z.im ≤ k from le_of_lt hz)), sub_add_cancel]

/-- The comparison constants at depth are fixed by the graph heights themselves. -/
theorem pressure_flat_bounds {p : ℂ → ℝ} {g : ℝ → ℝ} {H : ℝ} (hp : IsPressure p (below g))
    (hH : ∀ x, |g x| ≤ H) (z : ℂ) :
    max 0 (-H - z.im) ≤ p z ∧ p z ≤ max 0 (H - z.im) := by
  constructor
  · apply pressure_order (flat_isPressure (-H)) hp (Y := -H) _ _ z
    · intro w hw
      exact lt_of_lt_of_le hw (abs_le.mp (hH w.re)).1
    · exact fun _ hz => le_of_lt hz
  · apply pressure_order hp (flat_isPressure H) (Y := H) _ _ z
    · intro w hw
      exact lt_of_lt_of_le hw (abs_le.mp (hH w.re)).2
    · intro w hw
      exact le_trans (le_of_lt hw) (abs_le.mp (hH w.re)).2

theorem pressure_depth_bound {p : ℂ → ℝ} {g : ℝ → ℝ} {H : ℝ} (hp : IsPressure p (below g))
    (hH : ∀ x, |g x| ≤ H) {z : ℂ} (hz : z ∈ below g) : |p z + z.im| ≤ H := by
  have hy : z.im < H := lt_of_lt_of_le hz (abs_le.mp (hH z.re)).2
  obtain ⟨hl,hu⟩ := pressure_flat_bounds hp hH z
  rw [max_eq_right (sub_nonneg.mpr hy.le)] at hu
  have hl' := (le_max_right 0 (-H - z.im)).trans hl
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end Muskat.Proof
