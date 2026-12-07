module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! Approximate finite-secant corners and the relative topology of the time interval. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped Topology NNReal

namespace Muskat.Two

/-- Two affine fits on the closed punctured flanks, with slopes bounded by the
common Lipschitz constant of the graphs. Both flank lengths are positive. -/
def FlankFits (g : ℝ → ℝ) (x L ε ρ p q : ℝ) : Prop :=
  |p| ≤ L ∧ |q| ≤ L ∧ ∀ r ∈ Ioc 0 ρ,
    |g x - g (x - r) - p * r| ≤ ε * r ∧
    |g (x + r) - g x - q * r| ≤ ε * r

theorem FlankFits.mono {g : ℝ → ℝ} {x L ε ε' ρ ρ' p q : ℝ}
    (h : FlankFits g x L ε ρ p q) (he : ε ≤ ε') (hr : ρ' ≤ ρ) :
    FlankFits g x L ε' ρ' p q := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro r hrr
  have hh := h.2.2 r ⟨hrr.1, hrr.2.trans hr⟩
  exact ⟨hh.1.trans (mul_le_mul_of_nonneg_right he hrr.1.le),
    hh.2.trans (mul_le_mul_of_nonneg_right he hrr.1.le)⟩

/-- The actual, distinct secant slopes give simultaneous affine fits at all
positive tolerances, with the same two slopes at every tolerance. -/
theorem approxCorner {g : ℝ → ℝ} {x : ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) (hc : IsCorner g x) :
    ∃ p q : ℝ, p ≠ q ∧ ∀ ε > 0, ∃ ρ > 0, FlankFits g x L ε ρ p q := by
  obtain ⟨p, q, hpq, hp, hq⟩ := hc
  have hsec : ∀ a b r : ℝ, 0 < r → |a - b| = r → |(g a - g b) / r| ≤ L := by
    intro a b r hr hab
    rw [abs_div, abs_of_pos hr, div_le_iff₀ hr]
    simpa [Real.dist_eq, hab] using hg.dist_le_mul a b
  have hp' : |p| ≤ L := le_of_tendsto hp.abs (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hsec x (x-r) r hr (by rw [sub_sub_cancel, abs_of_pos hr]))
  have hq' : |q| ≤ L := le_of_tendsto hq.abs (by
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact hsec (x+r) x r hr (by rw [add_sub_cancel_left, abs_of_pos hr]))
  refine ⟨p, q, hpq, ?_⟩
  intro ε he
  obtain ⟨ρ, hρ, hfit⟩ := (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp
    ((Metric.tendsto_nhds.mp hp ε he).and (Metric.tendsto_nhds.mp hq ε he))
  refine ⟨ρ, hρ, hp', hq', ?_⟩
  intro r hr
  have hmul (y s : ℝ) (h : dist (y/r) s < ε) : |y-s*r| ≤ ε*r := by
    rw [Real.dist_eq, div_sub' hr.1.ne', abs_div, abs_of_pos hr.1, div_lt_iff₀ hr.1] at h
    simpa only [mul_comm r s] using h.le
  exact ⟨hmul _ _ (hfit hr).1, hmul _ _ (hfit hr).2⟩

/-- Count spacetime corners whose certified fits exclude nearby competing
events at each fixed comparison radius. All neighborhoods use the time subtype. -/
theorem isolatedCount {I : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ≥0}
    (hLip : ∀ t ∈ I, LipschitzWith L (f t)) {E : Set (I × ℝ)}
    (hcorner : ∀ e ∈ E, IsCorner (f e.1) e.2)
    (hiso : ∀ e ∈ E, ∃ ε > 0, ∀ ρ > 0, ∀ᶠ z in 𝓝 e,
      z ∈ E → (∃ p q, FlankFits (f z.1) z.2 L ε ρ p q) → z = e) :
    E.Countable := by
  classical
  let scale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hpos (n : ℕ) : 0 < scale n := by dsimp [scale]; positivity
  let classes (n m : ℕ) : Set (I × ℝ) := {e | e ∈ E ∧
    (∃ p q, FlankFits (f e.1) e.2 L (scale n) (scale m) p q) ∧
    (∀ᶠ z in 𝓝 e, z ∈ E →
      (∃ p q, FlankFits (f z.1) z.2 L (scale n) (scale m) p q) → z = e)}
  have hcount (n m : ℕ) : (classes n m).Countable := by
    apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro e he
    obtain ⟨U, hU, hopen, heU⟩ := mem_nhds_iff.mp he.2.2
    refine ⟨U, hopen, Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨heU, he⟩)⟩
    rintro z ⟨hzU,hz⟩
    exact hU hzU hz.1 hz.2.1
  apply (countable_iUnion fun n => countable_iUnion (hcount n)).mono
  intro e he
  obtain ⟨ε, hε, hnear⟩ := hiso e he
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨p,q,_,hfit⟩ := approxCorner (hLip _ e.1.2) (hcorner e he)
  obtain ⟨ρ,hρ,hh⟩ := hfit (scale n) (hpos n)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt hρ
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, he, ⟨p,q,hh.mono le_rfl hm.le⟩, ?_⟩⟩
  filter_upwards [hnear (scale m) (hpos m)] with z hz
  rintro hze ⟨p',q',hzf⟩
  exact hz hze ⟨p',q',hzf.mono hn.le le_rfl⟩

/-- A nonempty relative interior contains a closed interval of positive
length. Clipping the two ends of the ball covers neighborhoods of a and b. -/
theorem interval_of_interior {a b : ℝ} (hab : a < b) {A : Set (Icc a b)}
    (h : (interior A).Nonempty) : ∃ u v : Icc a b, u < v ∧ Icc u v ⊆ A := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let u : Icc a b := ⟨max a (x-r/2), le_max_left ..,
    max_le hab.le (by linarith [x.2.2])⟩
  let v : Icc a b := ⟨min b (x+r/2), le_min hab.le (by linarith [x.2.1]),
    min_le_left ..⟩
  refine ⟨u,v, ?_, ?_⟩
  · show max a (x-r/2) < min b (x+r/2)
    exact max_lt (lt_min hab (by linarith [x.2.1]))
      (lt_min (by linarith [x.2.2]) (by linarith))
  · intro y hy
    apply hball
    change |(y : ℝ) - x| < r
    have hu : (x : ℝ) - r/2 ≤ y := (le_max_right ..).trans hy.1
    have hv : (y : ℝ) ≤ x + r/2 := (show (y : ℝ) ≤ min b (x+r/2) from hy.2).trans (min_le_right ..)
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

/-- A compact class with at most one center over each time has a continuous
center function. Absence of intervals makes the time projection nowhere dense. -/
theorem compactSelector {a b : ℝ} (hab : a < b) {K : Set (Icc a b × ℝ)}
    (hK : IsCompact K) (hone : InjOn Prod.fst K) :
    IsCompact (Prod.fst '' K) ∧
    (∃ c : (Prod.fst '' K) → ℝ, Continuous c ∧ ∀ t : Prod.fst '' K, (t.val, c t) ∈ K) ∧
    ((∀ u v : Icc a b, u < v → ¬ Icc u v ⊆ Prod.fst '' K) →
      IsNowhereDense (Prod.fst '' K)) := by
  have hproj := hK.image continuous_fst
  refine ⟨hproj, ?_, ?_⟩
  · let π : K → Prod.fst '' K := fun z => ⟨z.val.1, ⟨z.val,z.2,rfl⟩⟩
    have hπ : Function.Bijective π := by
      constructor
      · intro x y heq
        exact Subtype.ext (hone x.2 y.2 (congrArg Subtype.val heq))
      · rintro ⟨t,z,hz,rfl⟩
        exact ⟨⟨z,hz⟩,rfl⟩
    letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
    let e : K ≃ₜ (Prod.fst '' K) :=
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective π hπ)
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)
    refine ⟨fun t => (e.symm t).val.2, continuous_snd.comp
      (continuous_subtype_val.comp e.symm.continuous), ?_⟩
    intro t
    have heq : (e.symm t).val.1 = t.val := congrArg Subtype.val (e.apply_symm_apply t)
    rw [← heq]
    exact (e.symm t).property
  · intro hnone
    apply hproj.isClosed.isNowhereDense_iff.mpr
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hne
    obtain ⟨u,v,huv,hs⟩ := interval_of_interior hab hne
    exact hnone u v huv hs

/-- The category argument works in the full closed interval, including its
two endpoints, for either analytical conclusion on the spacetime event set. -/
theorem categoryFinish {a b : ℝ} (hab : a < b) (E : Set (Icc a b × ℝ))
    (h : IsMeagre (Prod.fst '' E) ∨ E.Countable) :
    Dense (Prod.fst '' E)ᶜ ∧ (Prod.fst '' E)ᶜ ∈ residual (Icc a b) := by
  suffices hh : IsMeagre (Prod.fst '' E) from ⟨dense_of_mem_residual hh, hh⟩
  rcases h with hh | hh
  · exact hh
  have hsingle (t : Icc a b) : IsNowhereDense ({t} : Set (Icc a b)) := by
    apply isClosed_singleton.isNowhereDense_iff.mpr
    apply Set.not_nonempty_iff_eq_empty.mp
    intro hn
    obtain ⟨u,v,huv,hsub⟩ := interval_of_interior hab hn
    have hu : u = t := hsub (left_mem_Icc.mpr huv.le)
    have hv : v = t := hsub (right_mem_Icc.mpr huv.le)
    exact huv.ne (hu.trans hv.symm)
  apply (isMeagre_biUnion (hh.image Prod.fst) (f := fun t => {t})
    (fun t _ => (hsingle t).isMeagre)).mono
  intro t ht
  exact mem_iUnion₂.mpr ⟨t, ht, rfl⟩

end Muskat.Two
