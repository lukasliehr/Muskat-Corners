module

public import Mathlib

@[expose] public section

/-! # The two scalar thresholds for the pinned obstacle

A small value of the product of the reciprocal weight and the trace moment
forces the moment to be at most a constant times the imposed height.
Crossing that small branch is excluded by a simultaneous first-exit test.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Muskat.Proof

/-- Two continuous quantities cannot leave their allowed region if each
possible first boundary point is ruled out. -/
theorem simultaneous_first_exit {J Θ : ℝ → ℝ} {S j d : ℝ} (hj : 0 < j) (hd : 0 < d)
    (cJ : ContinuousOn J (Icc 0 S)) (cΘ : ContinuousOn Θ (Icc 0 S)) (J₀ : J 0 = 0) (Θ₀ : Θ 0 = 0)
    (exclude : ∀ t ∈ Icc 0 S, Θ t ≤ d → J t ≠ j)
    (improve : ∀ t ∈ Icc 0 S, J t ≤ j → Θ t ≤ d → Θ t ≤ d/2) :
    ∀ t ∈ Icc 0 S, J t < j ∧ Θ t ≤ d/2 := by
  let F (t : ℝ) := max (J t/j) (Θ t/d)
  have hc : ContinuousOn F (Icc 0 S) := (cJ.div_const _).sup (cΘ.div_const _)
  have h₀ : F 0 = 0 := by simp [F,J₀,Θ₀]
  intro t ht
  have H : F t < 1 := by
    by_contra! h
    obtain ⟨q,hq,heq⟩ := intermediate_value_Icc ht.1 (hc.mono (Icc_subset_Icc_right ht.2))
      (show (1:ℝ) ∈ Icc (F 0) (F t) from ⟨by rw [h₀]; norm_num,h⟩)
    have hqS : q ∈ Icc 0 S := ⟨hq.1,hq.2.trans ht.2⟩
    have hJ' : J q ≤ j := (div_le_one hj).mp ((le_max_left ..).trans_eq heq)
    have hΘ' : Θ q ≤ d := (div_le_one hd).mp ((le_max_right ..).trans_eq heq)
    have hJ := lt_of_le_of_ne hJ' (exclude q hqS hΘ')
    have hΘ := (improve q hqS hJ' hΘ').trans_lt (half_lt_self hd)
    exact (max_lt ((div_lt_one hj).mpr hJ) ((div_lt_one hd).mpr hΘ)).ne heq
  have hJ := (div_lt_one hj).mp ((le_max_left ..).trans_lt H)
  exact ⟨hJ,improve t ht hJ.le ((div_lt_one hd).mp ((le_max_right ..).trans_lt H)).le⟩

/-- The squared trace inequality has a small branch which is linear
in the loading. The threshold is independent of the reciprocal weight. -/
theorem trace_small_branch {a b d e : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (he : 0 ≤ e) :
    ∃ threshold > 0, ∃ M ≥ 1, ∀ {s J B : ℝ}, 0 ≤ s → 0 ≤ J → 0 ≤ B →
      (max (J-a*s) 0)^3 ≤ B*(b*s*J+d*J^2+e*s^2)^2 → B*J < threshold → J ≤ M*s := by
  let K := b+d+e+1
  have hK : 0 < K := by dsimp [K]; linarith
  let M := max (2*a) 1
  refine ⟨1/(8*K^2),by positivity,M,le_max_right ..,?_⟩
  intro s J B hs hJ hB hscalar hsmall
  by_contra! h
  have hsJ : s ≤ J := (by simpa using mul_le_mul_of_nonneg_right (le_max_right (2*a) 1) hs : s ≤ M*s).trans h.le
  have hJa : 2*a*s ≤ J := (mul_le_mul_of_nonneg_right (le_max_left (2*a) 1) hs).trans h.le
  have hpos : 0 < J := lt_of_le_of_lt (mul_nonneg (le_trans zero_le_one (le_max_right ..)) hs) h
  have hpow : (J/2)^3 ≤ (max (J-a*s) 0)^3 := by
    apply pow_le_pow_left₀ (by positivity : 0 ≤ J/2)
    exact (show J/2 ≤ J-a*s by linarith).trans (le_max_left ..)
  have hcost : b*s*J+d*J^2+e*s^2 ≤ K*J^2 := by
    have H := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsJ hJ) hb
    have H' := mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs hJ).mpr hsJ) he
    dsimp [K]
    nlinarith only [H,H',sq_nonneg J]
  have hsq := (sq_le_sq₀ (by positivity) (by positivity)).mpr hcost
  have H := hpow.trans (hscalar.trans (mul_le_mul_of_nonneg_left hsq hB))
  have hl := (lt_div_iff₀ (show 0 < 8*K^2 by positivity)).mp hsmall
  have hbad : J^3*(B*J*(8*K^2)) < J^3*1 :=
    mul_lt_mul_of_pos_left hl (pow_pos hpos 3)
  nlinarith only [H,hbad]

end Muskat.Proof
