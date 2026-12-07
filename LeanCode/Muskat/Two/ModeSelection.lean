module

public import Muskat.Two.ModeScale
public import Muskat.Two.PairCompactness

@[expose] public section

/-! Interpolation between dyadic radii and selection of one homogeneous cone mode. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology

namespace Muskat.Two

/-- All sequences of positive scales shrinking to zero have a subsequence
converging to a nonzero real multiple of this one fixed map. -/
def PureCornerLimits (Φ : ℂ → ℂ) (c : ℂ) (U : ℂ → ℂ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝[>] 0) →
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ γ : ℝ, γ ≠ 0 ∧
      TendstoLocallyUniformly (fun n => normalizedCornerMap Φ c (r (j n))) (fun z => γ • U z) atTop

namespace CornerModePair

variable {v : ℂ} (P : CornerModePair v)

theorem nearest_dyadic {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0)) :
    ∃ d : ℕ → ℕ, Tendsto d atTop atTop ∧ ∀ᶠ n in atTop, dyadic (d n)/r n ∈ Icc (1:ℝ) 2 := by
  let s (n : ℕ) := min (r n) 1
  have H (n : ℕ) := exists_nat_pow_near_of_lt_one (lt_min (hr n) zero_lt_one) (min_le_right (r n) 1)
    (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)<1)
  choose d hlo hhi using H
  have hD (n : ℕ) : dyadic (d n) < 2*(r n) := by
    have H := hlo n
    rw [pow_succ] at H
    change dyadic (d n)*(1/2) < min (r n) 1 at H
    linarith [min_le_left (r n) 1]
  have hℕ : Antitone dyadic := antitone_nat_of_succ_le (fun n => by
    change (1/2:ℝ)^(n+1) ≤ _; rw [pow_succ]; change dyadic n*(1/2) ≤ _; linarith [dyadic_pos n])
  have ht₀ := ht.mono_right (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
  refine ⟨d,tendsto_atTop.mpr (fun k => ?_),?_⟩
  · filter_upwards [ht₀.eventually_lt_const (half_pos (dyadic_pos k))] with n hn
    by_contra! h
    linarith [hℕ h.le,hD n]
  · filter_upwards [ht₀.eventually_lt_const zero_lt_one] with n hn
    refine ⟨(one_le_div (hr n)).mpr ?_,(div_le_iff₀ (hr n)).mpr (hD n).le⟩
    simpa only [dyadic,min_eq_left hn.le] using hhi n

theorem interpolated_share {Φ : ℂ → ℂ} {c : ℂ}
    (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r) {σ : ℝ}
    (H : Tendsto (fun n => P.share (normalizedCornerMap Φ c (dyadic n))) atTop (𝓝 σ))
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop (𝓝[>] 0))
    {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0)
    (hc : TendstoLocallyUniformly (fun n => normalizedCornerMap Φ c (r n)) (P.mix p q) atTop) :
    ∃ a > 0, P.share (P.mix (a^P.lowDegree*p) (a^P.highDegree*q)) = σ := by
  obtain ⟨d,hd,hclose⟩ := nearest_dyadic hr ht
  let s (n : ℕ) := dyadic (d n)/r n
  obtain ⟨a,ha,j,hj,hlim⟩ := isCompact_Icc.tendsto_subseq' (x := s) hclose.frequently
  have ha' : 0 < a := zero_lt_one.trans_le ha.1
  have hspos (n : ℕ) : 0 < s n := div_pos (dyadic_pos _) (hr n)
  have hc' : TendstoLocallyUniformly (fun n => normalizedCornerMap Φ c (r (j n))) (P.mix p q) atTop := locallyUniform_subseq hc hj
  have H1 := P.share_limit (fun a ha => hM _ ha) (hr := fun n => hr (j n)) (fun n => hspos (j n)) ha' hlim hn hc'
  have he (n : ℕ) : r (j n)*(s ∘ j) n = dyadic (d (j n)) := mul_div_cancel₀ _ (hr _).ne'
  change Tendsto (fun n => P.share (normalizedCornerMap Φ c (r (j n)*(s ∘ j) n))) atTop _ at H1
  simp_rw [he] at H1
  have H2 : Tendsto (fun n => P.share (normalizedCornerMap Φ c (dyadic (d (j n))))) atTop (𝓝 σ) := H.comp (hd.comp hj.tendsto_atTop)
  have heq := tendsto_nhds_unique H1 H2
  rw [←P.share_mix_scale p q ha',P.mix_scale _ _ ha'] at heq
  exact ⟨a,ha',heq⟩

/-- The nonzero mixed cone limits select the low mode at all small scales or
the high mode at all small scales. -/
theorem select_pure {Φ : ℂ → ℂ} {c : ℂ} (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r)
    (mixed : P.MixedLimits Φ c) :
    PureCornerLimits Φ c P.low ∨ PureCornerLimits Φ c P.high := by
  rcases P.dyadic_share_pure hM mixed with hlo | hhi
  · left
    intro r hr ht
    obtain ⟨j,hj,p,q,hn,hconv⟩ := mixed r hr ht
    obtain ⟨a,ha,he⟩ := P.interpolated_share hM hlo (fun n => hr (j n)) (ht.comp hj.tendsto_atTop) hn hconv
    have hn' := hn.imp (mul_ne_zero (rpow_pos_of_pos ha P.lowDegree).ne') (mul_ne_zero (rpow_pos_of_pos ha P.highDegree).ne')
    have hq := (P.share_mix_zero_iff hn').mp he
    have hq' := (mul_eq_zero.mp hq).resolve_left (rpow_pos_of_pos ha P.highDegree).ne'
    subst q
    exact ⟨j,hj,p,hn.resolve_right (by simp),by rwa [show P.mix p 0 = (fun z => p • P.low z) from funext (fun z => by simp [mix])] at hconv⟩
  · right
    intro r hr ht
    obtain ⟨j,hj,p,q,hn,hconv⟩ := mixed r hr ht
    obtain ⟨a,ha,he⟩ := P.interpolated_share hM hhi (fun n => hr (j n)) (ht.comp hj.tendsto_atTop) hn hconv
    have hn' := hn.imp (mul_ne_zero (rpow_pos_of_pos ha P.lowDegree).ne') (mul_ne_zero (rpow_pos_of_pos ha P.highDegree).ne')
    have hp := (P.share_mix_one_iff hn').mp he
    have hp' := (mul_eq_zero.mp hp).resolve_left (rpow_pos_of_pos ha P.lowDegree).ne'
    subst p
    exact ⟨j,hj,q,hn.resolve_left (by simp),by rwa [show P.mix 0 q = (fun z => q • P.high z) from funext (fun z => by simp [mix])] at hconv⟩

end CornerModePair
end Muskat.Two
