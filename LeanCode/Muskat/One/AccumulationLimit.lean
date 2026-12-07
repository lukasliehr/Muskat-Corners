module

public import Muskat.One.TerminalIntegral

@[expose] public section

/-! # Approaching an infinite pressure detector from earlier times -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem potential_accumulation_le (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) (c : ℂ) (R : ℝ) :
    accumulation (potential S.p t) c R ≤ ENNReal.ofReal t*accumulation (S.p t) c R := by
  rcases ht.eq_or_lt with rfl | ht
  · simp [potential,accumulation]
  unfold accumulation
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  rw [← ENNReal.ofReal_mul ht.le,← witness_eq_potential S ht.le]
  have H := (pressure_increment_bounds S (s := 0) le_rfl ht (sample c r)).2
  simp only [witness_of_nonpos S le_rfl,Pi.zero_apply,sub_zero] at H
  exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right H (pow_nonneg hr.1.le 3)).trans_eq (by ring))

/-- The pointwise continuous temporal potential detects divergence of the
instantaneous pressure through all previous times, including a possible
endpoint without an assumed time-continuous pressure. -/
theorem accumulation_left_top (S : OneFluid) {T : ℝ} (hT : 0 < T) (c : ℂ) (R : ℝ)
    (Htop : accumulation (potential S.p T) c R = ⊤) :
    accumulation (S.p T) c R = ⊤ ∧ Tendsto (fun t => accumulation (S.p t) c R) (𝓝[<] T) (𝓝 ⊤) := by
  let t (n : ℕ) := T*(1-(1/2:ℝ)^n)
  have ht (n : ℕ) : t n ∈ Ico 0 T := by
    refine ⟨mul_nonneg hT.le (sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))),?_⟩
    change T*(1-(1/2:ℝ)^n) < T
    nlinarith [mul_pos hT (pow_pos (by norm_num : (0:ℝ)<1/2) n)]
  have hm : Monotone t := fun n m hnm => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) hnm) _) hT.le
  have htlim : Tendsto t atTop (𝓝 T) := by
    simpa [t] using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
      (by norm_num : (1/2:ℝ)<1)).const_sub 1).const_mul T
  let f (n : ℕ) (r : ℝ) := ENNReal.ofReal (witness S (t n) (sample c r)/|r|^3)
  have hfm (n : ℕ) : Measurable (f n) := by
    apply ENNReal.measurable_ofReal.comp
    exact (((witness_continuous S _).comp (by unfold sample; fun_prop)).measurable).div
      (continuous_abs.measurable.pow_const 3)
  have hmono : Monotone f := fun n m hnm r => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (witness_mono S (ht n).1 (hm hnm) _) (pow_nonneg (abs_nonneg _) 3))
  have hseries : accumulation (potential S.p T) c R ≤ ⨆ n, accumulation (potential S.p (t n)) c R := by
    calc
      _ ≤ ∫⁻ r in Ioo 0 R, ⨆ n, f n r := by
        apply setLIntegral_mono' measurableSet_Ioo
        intro r hr
        have hlim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          (((continuousAt_potential_time S (sample c r) hT).tendsto.comp htlim).div_const (r^3))
        apply le_of_tendsto' hlim
        intro n
        apply le_iSup_of_le n
        simp only [f,abs_of_pos hr.1,witness_eq_potential S (ht n).1]; rfl
      _ = _ := by
        rw [lintegral_iSup hfm hmono]
        congr 1; funext n
        apply setLIntegral_congr_fun measurableSet_Ioo
        intro r hr; simp only [f,abs_of_pos hr.1,witness_eq_potential S (ht n).1]
  have unbounded (b : ℝ≥0∞) (hb : b < ⊤) : ∃ n, b < accumulation (S.p (t n)) c R := by
    by_contra! h
    have H : accumulation (potential S.p T) c R ≤ ENNReal.ofReal T*b := hseries.trans
      (iSup_le (fun n => (potential_accumulation_le S (ht n).1 c R).trans
        (mul_le_mul' (ENNReal.ofReal_le_ofReal (ht n).2.le) (h n))))
    rw [Htop] at H
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb.ne) (top_le_iff.mp H)
  constructor
  · by_contra h
    obtain ⟨n,hn⟩ := unbounded _ (lt_top_iff_ne_top.mpr h)
    exact hn.not_ge (accumulation_mono_time S c R (ht n).1 hT.le (ht n).2.le)
  · apply tendsto_order.mpr
    refine ⟨?_,fun b hb => (not_top_lt hb).elim⟩
    intro b hb
    obtain ⟨n,hn⟩ := unbounded b hb
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (ht n).2)] with t' ht'
    exact hn.trans_le (accumulation_mono_time S c R (ht n).1 ((ht n).1.trans (le_of_lt (show t n < t' from ht')))
      (le_of_lt (show t n < t' from ht')))

end Muskat.Proof
