module

public import Muskat.Two.ModeFraction

@[expose] public section

/-! Extracting the two possible cone coefficients by two evaluations on the right ray. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology

namespace Muskat.Two

structure CornerModePair (v : ℂ) where
  lowDegree : ℝ
  highDegree : ℝ
  low_pos : 0 < lowDegree
  low_lt_one : lowDegree < 1
  one_lt_high : 1 < highDegree
  high_lt_two : highDegree < 2
  low : ℂ → ℂ
  high : ℂ → ℂ
  low_cont : Continuous low
  high_cont : Continuous high
  low_scale : ∀ s : ℝ, 0 < s → ∀ z, low (s • z) = s^lowDegree • low z
  high_scale : ∀ s : ℝ, 0 < s → ∀ z, high (s • z) = s^highDegree • high z
  low_ray : (low v).re ≠ 0
  high_ray : (high v).re ≠ 0

namespace CornerModePair

variable {v : ℂ} (P : CornerModePair v)

def mix (p q : ℝ) (z : ℂ) := p • P.low z + q • P.high z

theorem mix_cont (p q : ℝ) : Continuous (P.mix p q) :=
  ((continuous_const (y := p)).smul P.low_cont).add ((continuous_const (y := q)).smul P.high_cont)

def lowCoeff (F : ℂ → ℂ) := (2:ℝ)^P.highDegree * (F v).re - (F ((2:ℝ) • v)).re

def highCoeff (F : ℂ → ℂ) := (F ((2:ℝ) • v)).re - (2:ℝ)^P.lowDegree * (F v).re

def share (F : ℂ → ℂ) := modeShare (P.lowCoeff F) (P.highCoeff F)

def gap := (2:ℝ)^P.highDegree - (2:ℝ)^P.lowDegree

theorem gap_pos : 0 < P.gap :=
  sub_pos.mpr (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (P.low_lt_one.trans P.one_lt_high))

theorem lowCoeff_mix (p q : ℝ) : P.lowCoeff (P.mix p q) = P.gap*(P.low v).re*p := by
  simp only [lowCoeff,mix,gap,P.low_scale 2 (by norm_num),P.high_scale 2 (by norm_num),Complex.add_re,Complex.smul_re,smul_eq_mul]; ring

theorem highCoeff_mix (p q : ℝ) : P.highCoeff (P.mix p q) = P.gap*(P.high v).re*q := by
  simp only [highCoeff,mix,gap,P.low_scale 2 (by norm_num),P.high_scale 2 (by norm_num),Complex.add_re,Complex.smul_re,smul_eq_mul]; ring

theorem coeff_nonzero {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) : P.lowCoeff (P.mix p q) ≠ 0 ∨ P.highCoeff (P.mix p q) ≠ 0 := by
  rw [P.lowCoeff_mix,P.highCoeff_mix]
  exact hn.imp (mul_ne_zero (mul_ne_zero P.gap_pos.ne' P.low_ray)) (mul_ne_zero (mul_ne_zero P.gap_pos.ne' P.high_ray))

theorem share_smul {F : ℂ → ℂ} {s : ℝ} (hs : s ≠ 0) :
    P.share (fun z => s • F z) = P.share F := by
  have hL : P.lowCoeff (fun z => s • F z) = s*P.lowCoeff F := by simp [lowCoeff,Complex.smul_re,smul_eq_mul]; ring
  have hH : P.highCoeff (fun z => s • F z) = s*P.highCoeff F := by simp [highCoeff,Complex.smul_re,smul_eq_mul]; ring
  unfold share modeShare
  rw [hL,hH,abs_mul,abs_mul,←mul_add,mul_div_mul_left _ _ (abs_ne_zero.mpr hs)]

theorem mix_scale (p q : ℝ) {s : ℝ} (hs : 0 < s) :
    (fun z => P.mix p q (s • z)) = P.mix (s^P.lowDegree*p) (s^P.highDegree*q) := by
  funext z; simp only [mix,P.low_scale s hs,P.high_scale s hs,smul_smul,mul_comm p,mul_comm q]

theorem share_mix_scale (p q : ℝ) {s : ℝ} (hs : 0 < s) :
    P.share (fun z => P.mix p q (s • z)) =
      modeShare (s^P.lowDegree*P.lowCoeff (P.mix p q)) (s^P.highDegree*P.highCoeff (P.mix p q)) := by
  rw [P.mix_scale _ _ hs,share,P.lowCoeff_mix,P.highCoeff_mix,P.lowCoeff_mix,P.highCoeff_mix]
  congr 1 <;> ring

theorem share_mix_zero_iff {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) : P.share (P.mix p q) = 0 ↔ q = 0 := by
  have ht := P.coeff_nonzero hn
  have h0 : 0 < |P.lowCoeff (P.mix p q)|+|P.highCoeff (P.mix p q)| := by
    rcases ht with h|h <;> first | exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _) | exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h)
  simp only [share,modeShare,div_eq_zero_iff,h0.ne',or_false,abs_eq_zero]
  simp [P.highCoeff_mix,P.gap_pos.ne',P.high_ray]

theorem share_mix_one_iff {p q : ℝ} (hn : p ≠ 0 ∨ q ≠ 0) : P.share (P.mix p q) = 1 ↔ p = 0 := by
  have ht := P.coeff_nonzero hn
  have h0 : 0 < |P.lowCoeff (P.mix p q)|+|P.highCoeff (P.mix p q)| := by
    rcases ht with h|h <;> first | exact add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _) | exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h)
  unfold share modeShare
  rw [div_eq_one_iff_eq h0.ne']
  simp [P.lowCoeff_mix,P.gap_pos.ne',P.low_ray]

theorem share_tendsto_dilate {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : TendstoLocallyUniformly F G l) (hc : Continuous G) {s : ι → ℝ} {a : ℝ} (hs : Tendsto s l (𝓝 a))
    (hne : P.lowCoeff (fun z => G (a • z)) ≠ 0 ∨ P.highCoeff (fun z => G (a • z)) ≠ 0) :
    Tendsto (fun n => P.share (fun z => F n (s n • z))) l (𝓝 (P.share (fun z => G (a • z)))) := by
  have hp (w : ℂ) := hF.tendsto_comp (hc.continuousAt (x := a • w)) (hs.smul_const w)
  have hr (w : ℂ) := Complex.continuous_re.continuousAt.tendsto.comp (hp w)
  have hL := ((hr v).const_mul ((2:ℝ)^P.highDegree)).sub (hr ((2:ℝ) • v))
  have hH := (hr ((2:ℝ) • v)).sub ((hr v).const_mul ((2:ℝ)^P.lowDegree))
  have hz : (|P.lowCoeff (fun z => G (a • z))|+|P.highCoeff (fun z => G (a • z))|) ≠ 0 := by
    rcases hne with h|h
    · exact (add_pos_of_pos_of_nonneg (abs_pos.mpr h) (abs_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr h)).ne'
  exact hH.abs.div (hL.abs.add hH.abs) hz

end CornerModePair
end Muskat.Two
