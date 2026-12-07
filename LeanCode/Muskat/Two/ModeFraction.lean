module

public import Mathlib

@[expose] public section

/-! Selection of a pure exponent by scale contraction of the higher-mode fraction. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology

namespace Muskat.Two

/-- If the high-degree share contracts at each smaller dyadic radius whenever
it stays below any fixed threshold short of one, the dyadic sequence is pure. -/
theorem dyadic_fraction_limit {a : ℕ → ℝ} (hb : ∀ n, a n ∈ Icc (0:ℝ) 1)
    (contract : ∀ A ∈ Ioo (0:ℝ) 1, ∃ μ ∈ Ioo (0:ℝ) 1, ∀ ε > 0,
      ∀ᶠ n in atTop, a n ≤ A → a (n+1) ≤ μ*a n+ε) :
    Tendsto a atTop (𝓝 0) ∨ Tendsto a atTop (𝓝 1) := by
  by_cases hall : ∀ A ∈ Ioo (0:ℝ) 1, ∀ᶠ n in atTop, A < a n
  · right
    apply tendsto_order.mpr
    refine ⟨fun l hl => ?_,fun u hu => Eventually.of_forall (fun n => (hb n).2.trans_lt hu)⟩
    obtain ⟨A,hA₁,hA₂⟩ := exists_between (max_lt hl (by norm_num : (0:ℝ)<1))
    exact (hall A ⟨(le_max_right ..).trans_lt hA₁,hA₂⟩).mono fun n hn => ((le_max_left ..).trans_lt hA₁).trans hn
  left
  push Not at hall
  obtain ⟨A,hA,fre⟩ := hall
  obtain ⟨μ,hμ,H⟩ := contract A hA
  have he : 0 < (1-μ)*A := mul_pos (sub_pos.mpr hμ.2) hA.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (H _ he)
  obtain ⟨n₀,h₀,hn₀⟩ := (fre.and_eventually (eventually_ge_atTop N)).exists
  have trap : ∀ n ≥ n₀, a n ≤ A := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact h₀
    | succ n hn ih =>
      have HH := hN n (hn₀.trans hn) ih
      nlinarith only [HH,mul_le_mul_of_nonneg_left ih hμ.1.le]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n₁,hn₁⟩ := eventually_atTop.mp (H ((1-μ)*(ε/2)) (mul_pos (sub_pos.mpr hμ.2) (half_pos hε)))
  let C := max n₀ n₁
  have geom (k : ℕ) : a (C+k) ≤ μ^k + ε/2 := by
    induction k with
    | zero => simp only [add_zero,pow_zero]; linarith [(hb C).2]
    | succ k ih =>
      have hn : n₀ ≤ C+k := (le_max_left ..).trans (Nat.le_add_right ..)
      have hn' : n₁ ≤ C+k := (le_max_right ..).trans (Nat.le_add_right ..)
      have HH := hn₁ _ hn' (trap _ hn)
      rw [pow_succ]; change a (C+k+1) ≤ _; nlinarith only [HH,mul_le_mul_of_nonneg_left ih hμ.1.le]
  obtain ⟨m,hm⟩ := eventually_atTop.mp ((tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2).eventually_lt_const (half_pos hε))
  filter_upwards [eventually_ge_atTop (C+m)] with n hn
  have hC : C ≤ n := (Nat.le_add_right ..).trans hn
  have H' := geom (n-C)
  rw [Nat.add_sub_of_le hC] at H'
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hb n).1]
  linarith [hm (n-C) (by omega)]

def modeShare (p q : ℝ) := |q|/(|p|+|q|)

theorem modeShare_range (p q : ℝ) : modeShare p q ∈ Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg (abs_nonneg _) (add_nonneg (abs_nonneg _) (abs_nonneg _)),?_⟩
  rcases (add_nonneg (abs_nonneg p) (abs_nonneg q)).eq_or_lt with h | hp
  · simp [modeShare,←h]
  · exact (div_le_one hp).mpr (le_add_of_nonneg_left (abs_nonneg _))

/-- Uniform contraction of the ratio under the positive dilation eigenvalues.
The upper bound is strict when the higher-mode share is bounded away from one. -/
theorem modeShare_contraction {l h A : ℝ} (hh : 0 < h) (hl : h < l) (hA : A ∈ Ioo (0:ℝ) 1) :
    ∃ μ ∈ Ioo (0:ℝ) 1, ∀ {p q : ℝ}, p ≠ 0 ∨ q ≠ 0 → modeShare p q ≤ A →
      modeShare (l*p) (h*q) ≤ μ*modeShare p q := by
  let d := l-(l-h)*A
  have hd : h < d := by dsimp [d]; nlinarith [mul_pos (sub_pos.mpr hl) (sub_pos.mpr hA.2)]
  have hd' := hh.trans hd
  refine ⟨h/d,⟨div_pos hh hd',(div_lt_one hd').mpr hd⟩,?_⟩
  intro p q hn hb
  have hpq : 0 < |p|+|q| := by rcases hn with hp|hq <;> first | exact add_pos_of_pos_of_nonneg (abs_pos.mpr hp) (abs_nonneg _) | exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr hq)
  have hl' := hh.trans hl
  have hsum : 0 < l*|p|+h*|q| := by
    rcases hn with hp|hq
    · exact add_pos_of_pos_of_nonneg (mul_pos hl' (abs_pos.mpr hp)) (mul_nonneg hh.le (abs_nonneg _))
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hl'.le (abs_nonneg _)) (mul_pos hh (abs_pos.mpr hq))
  have H := (div_le_iff₀ hpq).mp hb
  have hD : d*(|p|+|q|) ≤ l*|p|+h*|q| := by
    dsimp [d]; nlinarith only [mul_le_mul_of_nonneg_left H (sub_nonneg.mpr hl.le)]
  simp only [modeShare,abs_mul,abs_of_pos hl',abs_of_pos hh]
  rw [div_mul_div_comm]
  exact div_le_div_of_nonneg_left (mul_nonneg hh.le (abs_nonneg _)) (mul_pos hd' hpq) hD

end Muskat.Two
