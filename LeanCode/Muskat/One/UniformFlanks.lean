module

public import Muskat.One.FlankScale

@[expose] public section

/-! # Uniform convergence of the two flank derivatives from small secants -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The uniform small-displacement hypothesis used in the varying-center
argument. The estimate is simultaneous for the full requested time set. -/
def SmallDisplacement (S : Muskat.OneFluid) (x : ℝ) (J : Set ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y : ℝ, |y-x| < δ → ∀ t ∈ J, |S.f t y-S.f 0 y| ≤ ε*|y-x|

theorem initial_flank_data {g : ℝ → ℝ} {x mL mR : ℝ} (hs : InitialSides g x mL mR) (left : Bool) :
    (∀ᶠ y in 𝓝[flank left x] x, DifferentiableAt ℝ g y) ∧
      Tendsto (deriv g) (𝓝[flank left x] x) (𝓝 (if left then mL else mR)) := by
  obtain ⟨⟨δ,hδ,hd⟩,hl,hr⟩ := hs
  refine ⟨?_,by cases left <;> first | exact hl | exact hr⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds (by linarith : x-δ < x) (by linarith : x < x+δ))] with y hy hy'
  apply (hd.differentiableOn (by simp)).differentiableAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds _)
  cases left
  · exact Or.inr ⟨hy,hy'.2⟩
  · exact Or.inl ⟨hy'.1,hy⟩

/-- The full one-sided `SlopesApproach` predicate, including actual derivatives
at each time in the set and a single spatial neighborhood for those times. -/
theorem slopes_of_small_displacement (S : Muskat.OneFluid) {x mL mR : ℝ} (hs : InitialSides (S.f 0) x mL mR)
    {J : Set ℝ} (hn : ∀ t ∈ J, 0 ≤ t) (hsmall : SmallDisplacement S x J) (left : Bool) :
    SlopesApproach S.f J (𝓝[flank left x] x) (if left then mL else mR) := by
  let side := 𝓝[flank left x] x
  let m := if left then mL else mR
  obtain ⟨hgd,hder⟩ := initial_flank_data hs left
  obtain ⟨L,hL⟩ := S.lipschitz
  intro ε hε
  by_contra hn'
  have bad : ∃ᶠ y in side, ∃ t ∈ J, ¬∃ d : ℝ, HasDerivAt (S.f t) d y ∧ |d-m| < ε := by
    intro H
    apply hn' (H.mono (fun y hy t ht => ?_))
    by_contra h
    exact hy ⟨t,ht,h⟩
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr (n) : 0 < r n := by dsimp [r]; positivity
  have hlimr : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have get (n : ℕ) : ∃ y ∈ flank left x, dist y x < r n ∧ DifferentiableAt ℝ (S.f 0) y ∧
      |deriv (S.f 0) y-m| < ε ∧ ∃ t ∈ J, ¬∃ d : ℝ, HasDerivAt (S.f t) d y ∧ |d-m| < ε := by
    have H : ∀ᶠ y in side, y ∈ flank left x ∧ dist y x < r n ∧ DifferentiableAt ℝ (S.f 0) y ∧ |deriv (S.f 0) y-m| < ε := by
      filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds x (hr n)),hgd,Metric.tendsto_nhds.mp hder ε hε] with y hy hδ hg hd
      exact ⟨hy,mem_ball.mp hδ,hg,hd⟩
    obtain ⟨y,hb,hy⟩ := (bad.and_eventually H).exists
    exact ⟨y,hy.1,hy.2.1,hy.2.2.1,hy.2.2.2,hb⟩
  choose p hside hpdist hdiff hd0 τ hτ hbad using get
  have hp : Tendsto p atTop (𝓝[flank left x] x) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨Metric.tendsto_nhds.mpr ?_,Eventually.of_forall hside⟩
    intro δ hδ
    filter_upwards [hlimr (Iio_mem_nhds hδ)] with n hh using (hpdist n).trans hh
  have ht (n : ℕ) : 0 < τ n := by
    rcases (hn _ (hτ n)).eq_or_lt with h | h
    · exact (hbad n (h ▸ ⟨_,(hdiff n).hasDerivAt,hd0 n⟩)).elim
    · exact h
  have hg (n : ℕ) : S.f 0 (p n) < S.f (τ n) (p n) := strict_lift_of_differentiable S le_rfl (ht n) (hdiff n)
  have hrat : Tendsto (fun n => (S.f (τ n) (p n)-S.f 0 (p n))/|p n-x|) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨η,hη,h⟩ := hsmall (δ/2) (half_pos hδ)
    filter_upwards [hp.mono_right nhdsWithin_le_nhds (ball_mem_nhds x hη)] with n hn'
    have he := h (p n) (mem_ball.mp hn') _ (hτ n)
    have hx := abs_pos.mpr (sub_ne_zero.mpr (flank_ne (hside n)))
    rw [Real.dist_eq,sub_zero,abs_div,abs_abs,div_lt_iff₀ hx]
    linarith [mul_lt_mul_of_pos_right (half_lt_self hδ) hx]
  obtain ⟨σ,_,H⟩ := flank_derivative_subsequence S hL hgd hder hp ht hg hrat
  obtain ⟨n,hn⟩ := (Metric.tendsto_nhds.mp H ε hε).exists
  exact hbad (σ n) ⟨_,(released_analytic S (ht _) (hg _)).differentiableAt.hasDerivAt,hn⟩

theorem uniform_flanks (S : Muskat.OneFluid) {x mL mR : ℝ} (hs : InitialSides (S.f 0) x mL mR)
    {J : Set ℝ} (hn : ∀ t ∈ J, 0 ≤ t) (hd : SmallDisplacement S x J) :
    SlopesApproach S.f J (𝓝[<] x) mL ∧ SlopesApproach S.f J (𝓝[>] x) mR :=
  ⟨slopes_of_small_displacement S hs hn hd true,slopes_of_small_displacement S hs hn hd false⟩

end Muskat.Proof
