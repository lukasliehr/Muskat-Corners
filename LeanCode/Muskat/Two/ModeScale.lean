module

public import Muskat.Two.ModePair
public import Muskat.Two.NormalizedCornerMap

@[expose] public section

/-! Scale dynamics of the two evaluational cone coefficients. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology

namespace Muskat.Two.CornerModePair

variable {v : ℂ} (P : CornerModePair v)

/-- Every shrinking sequence has a subsequence converging locally uniformly to
a nonzero real combination of the two fixed physical modes. -/
def MixedLimits (Φ : ℂ → ℂ) (c : ℂ) : Prop :=
  ∀ r : ℕ → ℝ, (∀ n, 0 < r n) → Tendsto r atTop (𝓝[>] 0) →
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∃ p q : ℝ, (p ≠ 0 ∨ q ≠ 0) ∧
      TendstoLocallyUniformly (fun n => normalizedCornerMap Φ c (r (j n))) (P.mix p q) atTop

def dyadic (n : ℕ) := (1/2:ℝ)^n

theorem dyadic_pos (n : ℕ) : 0 < dyadic n := pow_pos (by norm_num) _

theorem dyadic_zero : Tendsto dyadic atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
  ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),Eventually.of_forall dyadic_pos⟩

theorem share_rescale {Φ : ℂ → ℂ} {c : ℂ} (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    P.share (normalizedCornerMap Φ c (r*s)) = P.share (fun z => normalizedCornerMap Φ c r (s • z)) := by
  let k := (coordinateAmplitude Φ c (r*s))⁻¹*coordinateAmplitude Φ c r
  have hk : k ≠ 0 := mul_ne_zero (inv_ne_zero (hM _ (mul_pos hr hs)).ne') (hM _ hr).ne'
  have he : normalizedCornerMap Φ c (r*s) = fun z => k • normalizedCornerMap Φ c r (s • z) := by
    funext z
    change (coordinateAmplitude Φ c (r*s))⁻¹ • (Φ (zoom c (r*s) z)-Φ c) = _
    rw [normalizedCornerMap_value_zoom c (hM _ hr).ne',smul_smul]
  rw [he,P.share_smul hk]

theorem share_limit {Φ : ℂ → ℂ} {c : ℂ} (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r)
    {r s : ℕ → ℝ} (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n) {a p q : ℝ} (ha : 0 < a)
    (ht : Tendsto s atTop (𝓝 a)) (hn : p ≠ 0 ∨ q ≠ 0)
    (H : TendstoLocallyUniformly (fun n => normalizedCornerMap Φ c (r n)) (P.mix p q) atTop) :
    Tendsto (fun n => P.share (normalizedCornerMap Φ c (r n*s n))) atTop
      (𝓝 (modeShare (a^P.lowDegree*P.lowCoeff (P.mix p q)) (a^P.highDegree*P.highCoeff (P.mix p q)))) := by
  simp_rw [P.share_rescale hM (hr _) (hs _)]
  rw [←P.share_mix_scale _ _ ha]
  apply P.share_tendsto_dilate H (P.mix_cont ..) ht
  rw [P.mix_scale _ _ ha]
  exact P.coeff_nonzero (hn.imp (mul_ne_zero (Real.rpow_pos_of_pos ha _).ne') (mul_ne_zero (Real.rpow_pos_of_pos ha _).ne'))

theorem share_limit_one {r : ℕ → ℝ} {Φ : ℂ → ℂ} {c : ℂ} (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r)
    (hr : ∀ n, 0 < r n) {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0)
    (H : TendstoLocallyUniformly (fun n => normalizedCornerMap Φ c (r n)) (P.mix p q) atTop) :
    Tendsto (fun n => P.share (normalizedCornerMap Φ c (r n))) atTop (𝓝 (P.share (P.mix p q))) := by
  simpa only [one_rpow,one_mul,mul_one,share] using P.share_limit (s := fun _ => 1) hM hr (fun _ => one_pos) one_pos tendsto_const_nhds hn H

theorem dyadic_share_pure {Φ : ℂ → ℂ} {c : ℂ} (hM : ∀ r > 0, 0 < coordinateAmplitude Φ c r)
    (mixed : P.MixedLimits Φ c) :
    let a (n : ℕ) := P.share (normalizedCornerMap Φ c (dyadic n))
    Tendsto a atTop (𝓝 0) ∨ Tendsto a atTop (𝓝 1) := by
  intro a
  apply dyadic_fraction_limit (fun n => modeShare_range ..)
  intro A hA
  let h := (1/2:ℝ)
  have hh : 0<h := by norm_num [h]
  have h₁ := Real.rpow_pos_of_pos hh P.highDegree
  have h₂ := Real.rpow_lt_rpow_of_exponent_gt hh (by norm_num [h]) (P.low_lt_one.trans P.one_lt_high)
  obtain ⟨μ,hμ,Hμ⟩ := modeShare_contraction h₁ h₂ hA
  refine ⟨μ,hμ,?_⟩
  intro ε hε
  by_contra hb
  have hf : ∃ᶠ n in atTop, ¬(a n ≤ A → a (n+1) ≤ μ*a n+ε) := not_eventually.mp hb
  obtain ⟨ns,hns,H⟩ := exists_seq_forall_of_frequently hf
  let r (n : ℕ) := dyadic (ns n)
  obtain ⟨j,hj,p,q,hn,HC⟩ := mixed r (fun n => dyadic_pos _) (dyadic_zero.comp hns)
  have lim := P.share_limit_one hM (fun n => dyadic_pos (ns (j n))) hn HC
  have lim' := P.share_limit (s := fun _ => h) hM (fun n => dyadic_pos (ns (j n))) (fun _ => hh) hh tendsto_const_nhds hn HC
  have hdy (n : ℕ) : dyadic (n+1)=dyadic n*h := pow_succ _ _
  change Tendsto (fun n => a (ns (j n))) atTop (𝓝 (P.share (P.mix p q))) at lim
  simp_rw [←hdy] at lim'
  change Tendsto (fun n => a (ns (j n)+1)) atTop _ at lim'
  have bad (n : ℕ) : a (ns n) ≤ A ∧ μ*a (ns n)+ε < a (ns n+1) := by
    have he := H n; push Not at he; exact he
  have hlow : P.share (P.mix p q) ≤ A := le_of_tendsto' lim (fun n => (bad (j n)).1)
  have hbad := le_of_tendsto_of_tendsto' ((lim.const_mul μ).add_const ε) lim' (fun n => (bad (j n)).2.le)
  have HU : modeShare (h^P.lowDegree*P.lowCoeff (P.mix p q)) (h^P.highDegree*P.highCoeff (P.mix p q)) ≤ μ*P.share (P.mix p q) := Hμ (P.coeff_nonzero hn) hlow
  linarith only [hbad,HU,hε]

end Muskat.Two.CornerModePair
