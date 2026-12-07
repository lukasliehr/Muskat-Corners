module

public import Mathlib

@[expose] public section

/-! # Convergence of bounded energies with isolated stationary values -/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace Muskat.Proof

/-- A bounded differentiable curve converges to a stationary value if its
velocity is eventually uniformly positive near each nonstationary candidate
and there are only finitely many stationary values. -/
theorem isolated_stationary_limit {w d : ℝ → ℝ} (hd : ∀ s, HasDerivAt w (d s) s)
    {M : ℝ} (hb : ∀ s, |w s| ≤ M) {Z : Set ℝ} (hZ : Z.Finite)
    (hreg : ∀ v ∉ Z, ∃ δ > 0, ∃ c > 0, ∀ᶠ s in atTop, |w s-v| < δ → c ≤ d s) :
    ∃ a ∈ Z, Tendsto w atTop (𝓝 a) := by
  have hup : atTop.IsBoundedUnder (· ≤ ·) w := ⟨M, by change ∀ᶠ s in atTop, w s ≤ M; exact Eventually.of_forall fun s => (abs_le.mp (hb s)).2⟩
  have hlo : atTop.IsBoundedUnder (· ≥ ·) w := ⟨-M, by change ∀ᶠ s in atTop, -M ≤ w s; exact Eventually.of_forall fun s => (abs_le.mp (hb s)).1⟩
  let a := liminf w atTop
  let b := limsup w atTop
  have hab : a ≤ b := liminf_le_limsup hup hlo
  have hEq : a = b := by
    by_contra hn
    have hl := lt_of_le_of_ne hab hn
    obtain ⟨v,hv,hvZ⟩ := (Set.Ioo_infinite hl).exists_notMem_finite hZ
    obtain ⟨δ,hδ,c,hc,h⟩ := hreg v hvZ
    obtain ⟨T,hT⟩ := eventually_atTop.mp h
    have hhigh := frequently_lt_of_lt_limsup hlo.isCoboundedUnder_le (show v < limsup w atTop from hv.2)
    have hlow := frequently_lt_of_liminf_lt hup.isCoboundedUnder_ge (show liminf w atTop < v from hv.1)
    obtain ⟨s,hws,hs⟩ := (hhigh.and_eventually (eventually_ge_atTop T)).exists
    obtain ⟨t,hwt,ht⟩ := (hlow.and_eventually (eventually_ge_atTop s)).exists
    have H := image_le_of_liminf_slope_right_lt_deriv_boundary (f := fun _ => v) (f' := fun _ => 0) (B := w) (B' := d)
      (a := s) (b := t) continuousOn_const (fun x hx r hr => (Eventually.of_forall (fun y => by
        simpa [slope_def_field] using hr : ∀ y, slope (fun _ : ℝ => v) x y < r)).frequently)
      hws.le hd (fun x hx hxv => by
        have H' := hT x (hs.trans hx.1) (by simp [← hxv,hδ])
        exact hc.trans_le H') (right_mem_Icc.mpr ht)
    exact hwt.not_ge H
  have hlim : Tendsto w atTop (𝓝 a) := tendsto_of_liminf_eq_limsup rfl hEq.symm hup hlo
  refine ⟨a,?_,hlim⟩
  by_contra hn
  obtain ⟨δ,hδ,c,hc,h⟩ := hreg a hn
  have H := (Metric.tendsto_nhds.mp hlim δ hδ).mp h
  obtain ⟨T,hT⟩ := eventually_atTop.mp H
  let s := T+(2*|M|+1)/c
  have hT' : T < s := lt_add_of_pos_right _ (by positivity)
  obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope w d hT'
    (fun z _ => (hd z).continuousAt.continuousWithinAt) (fun z _ => hd z)
  have hh := (le_div_iff₀ (sub_pos.mpr hT')).mp ((hT y hy.1.le).trans_eq hy')
  have he : c*(s-T) = 2*|M|+1 := by dsimp [s]; field_simp; ring
  linarith [(abs_le.mp (hb s)).2,(abs_le.mp (hb T)).1,le_abs_self M]

/-- A sequential form of the stationary-level hypothesis. Any sequence on which
the energy tends to a level and the derivative is asymptotically bounded above
by zero must have a stationary limiting level. -/
theorem isolated_stationary_limit_of_sequences {w d : ℝ → ℝ} (hd : ∀ s, HasDerivAt w (d s) s)
    {M : ℝ} (hb : ∀ s, |w s| ≤ M) {Z : Set ℝ} (hZ : Z.Finite)
    (hseq : ∀ (s e : ℕ → ℝ) (v : ℝ), Tendsto s atTop atTop → Tendsto (w ∘ s) atTop (𝓝 v) →
      Tendsto e atTop (𝓝 0) → (∀ n, d (s n) ≤ e n) → v ∈ Z) : ∃ a ∈ Z, Tendsto w atTop (𝓝 a) := by
  apply isolated_stationary_limit hd hb hZ
  intro v hv
  by_contra hn
  push Not at hn
  let e (n : ℕ) := (1/2:ℝ)^n
  have he (n : ℕ) : 0 < e n := by dsimp [e]; positivity
  have hl : Tendsto e atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have get (n : ℕ) : ∃ s : ℝ, (n : ℝ) ≤ s ∧ |w s-v| < e n ∧ d s < e n := by
    have H := hn (e n) (he n) (e n) (he n)
    obtain ⟨s,h,hs⟩ := (H.and_eventually (eventually_ge_atTop (n:ℝ))).exists
    exact ⟨s,hs,h⟩
  choose s hs hv' hd' using get
  apply hv (hseq s e v (tendsto_atTop_mono hs tendsto_natCast_atTop_atTop) _ hl (fun n => (hd' n).le))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hl (Iio_mem_nhds hε)] with n hn using (hv' n).trans hn

end Muskat.Proof
