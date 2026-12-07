module

public import Muskat.One.ChartPhase
public import Muskat.Analysis.BoundaryGradient

@[expose] public section

/-! Logarithmic derivatives on the pressure ray and quantitative radial power laws. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- Logarithm of the derivative after its corner power has been removed. -/
def logCorrection (b : ℝ) (z : ℂ) :=
  Complex.log (deriv C.F z) - (b : ℂ)*(Complex.log (Complex.I*z) - (π/2 : ℝ)*Complex.I)

theorem logCorrection_hasDerivAt (b : ℝ) {z : ℂ} (hz : z.im < 0) :
    HasDerivAt (C.logCorrection b)
      (deriv (deriv C.F) z / deriv C.F z - b/z) z := by
  have H := ((C.analytic.deriv _ hz).differentiableAt.hasDerivAt.clog (Or.inl (C.deriv_re _ hz))).sub
    (((((hasDerivAt_id z).const_mul Complex.I).clog (Or.inl (by simp [hz]))).sub_const
        ((π/2 : ℝ)*Complex.I)).const_mul (b : ℂ))
  apply H.congr_deriv
  simp only [id_eq, mul_one, div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  linear_combination (norm := ring_nf) (b : ℂ) * z⁻¹ * Complex.I_sq

theorem logCorrection_im (b : ℝ) (z : ℂ) :
    (C.logCorrection b z).im = (deriv C.F z).arg - b*lowerAngle z := by
  simp [logCorrection,lowerAngle,Complex.mul_im,Complex.log_im]

theorem logCorrection_re (b : ℝ) {y : ℝ} (hy : 0 < y) :
    (C.logCorrection b (-(y : ℂ)*Complex.I)).re =
      Real.log ‖deriv C.F (-(y : ℂ)*Complex.I)‖ - b*Real.log y := by
  simp [logCorrection,Complex.mul_re,Complex.log_re,abs_of_pos hy]

theorem scaled_logCorrection_deriv {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    let b := (arctan mR-arctan mL)/π
    Tendsto (fun y : ℝ => y * ‖deriv (C.logCorrection b) (-(y : ℂ)*Complex.I)‖)
      (𝓝[>] 0) (𝓝 0) := by
  intro b
  apply scaled_deriv_tendsto_zero_of_im_limit (b := arctan mR)
  · exact fun z hz => (C.logCorrection_hasDerivAt b hz).differentiableAt.differentiableWithinAt
  · simpa only [C.logCorrection_im] using C.derivative_phase hg hs

theorem logCorrection_real_deriv (b : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ => (C.logCorrection b (-(t : ℂ)*Complex.I)).re)
      ((-Complex.I)*deriv (C.logCorrection b) (-(y : ℂ)*Complex.I)).re y := by
  have hz : (-(y : ℂ)*Complex.I).im < 0 := by simpa
  have HD := (C.logCorrection_hasDerivAt b hz).differentiableAt.hasDerivAt
  have hline : HasDerivAt (fun t : ℝ => -(t : ℂ)*Complex.I) (-Complex.I) y := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).neg.mul_const Complex.I
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y ((HD.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt y hline)

/-- A pair of power bounds valid with constant one at every pair of sufficiently small
heights. The two exponents differ by an arbitrarily prescribed error. -/
theorem derivative_ray_powers {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    {ε : ℝ} (hε : 0 < ε) :
    let b := (arctan mR-arctan mL)/π
    ∃ r > 0, ∀ v y : ℝ, 0 < v → v ≤ y → y ≤ r →
      (v/y)^(b+ε) ≤ ‖deriv C.F (-(v : ℂ)*Complex.I)‖/‖deriv C.F (-(y : ℂ)*Complex.I)‖ ∧
      ‖deriv C.F (-(v : ℂ)*Complex.I)‖/‖deriv C.F (-(y : ℂ)*Complex.I)‖ ≤ (v/y)^(b-ε) := by
  intro b
  let W (y : ℝ) := (C.logCorrection b (-(y : ℂ)*Complex.I)).re
  let D (y : ℝ) := ‖deriv C.F (-(y : ℂ)*Complex.I)‖
  have hD (y : ℝ) (hy : 0 < y) : 0 < D y := norm_pos_iff.mpr (fun he =>
    (C.deriv_re (-(y : ℂ)*Complex.I) (by simpa)).not_ge (by rw [he]; simp))
  obtain ⟨r, hr, hsmall⟩ := Metric.tendsto_nhdsWithin_nhds.mp (C.scaled_logCorrection_deriv hg hs) ε hε
  refine ⟨r/2, half_pos hr,?_⟩
  intro v y hv hvy hyr
  have hy : 0 < y := hv.trans_le hvy
  have dW (s : ℝ) (hsp : 0 < s) : HasDerivAt W ((-Complex.I)*deriv (C.logCorrection b)
    (-(s : ℂ)*Complex.I)).re s := C.logCorrection_real_deriv b hsp
  have hDW (s : ℝ) (hvs : s ∈ Icc v y) : |deriv W s| ≤ ε/s := by
    have hsp := hv.trans_le hvs.1
    have H := hsmall (show s ∈ Ioi 0 from hsp) (show dist s 0 < r by
      rw [dist_zero_right,Real.norm_eq_abs,abs_of_pos hsp]; linarith [hvs.2])
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hsp.le (norm_nonneg _))] at H
    rw [(dW s hsp).deriv, le_div_iff₀ hsp]
    have hn := Complex.abs_re_le_norm ((-Complex.I)*deriv (C.logCorrection b) (-(s : ℂ)*Complex.I))
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at hn
    linarith [mul_le_mul_of_nonneg_right hn hsp.le]
  let A (t : ℝ) := W t + ε*Real.log t
  let B (t : ℝ) := W t - ε*Real.log t
  have dA (s : ℝ) (hsp : 0 < s) : HasDerivAt A (deriv W s + ε/s) s := by
    simpa [A, Pi.add_def, div_eq_mul_inv] using (dW s hsp).differentiableAt.hasDerivAt.add ((Real.hasDerivAt_log hsp.ne').const_mul ε)
  have dB (s : ℝ) (hsp : 0 < s) : HasDerivAt B (deriv W s - ε/s) s := by
    simpa [B, Pi.sub_def, div_eq_mul_inv] using (dW s hsp).differentiableAt.hasDerivAt.sub ((Real.hasDerivAt_log hsp.ne').const_mul ε)
  have hA := monotoneOn_of_deriv_nonneg (convex_Icc v y)
    (fun s hs => (dA s (hv.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (dA s (hv.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(dA s (hv.trans_le (interior_subset hs).1)).deriv]
                    linarith [(abs_le.mp (hDW s (interior_subset hs))).1])
  have hB := antitoneOn_of_deriv_nonpos (convex_Icc v y)
    (fun s hs => (dB s (hv.trans_le hs.1)).continuousAt.continuousWithinAt)
    (fun s hs => (dB s (hv.trans_le (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
    (fun s hs => by rw [(dB s (hv.trans_le (interior_subset hs).1)).deriv]
                    linarith [(abs_le.mp (hDW s (interior_subset hs))).2])
  have h1 := hA (left_mem_Icc.mpr hvy) (right_mem_Icc.mpr hvy) hvy
  have h2 := hB (left_mem_Icc.mpr hvy) (right_mem_Icc.mpr hvy) hvy
  dsimp only [A,B,W] at h1 h2
  rw [C.logCorrection_re b hv,C.logCorrection_re b hy] at h1 h2
  change _ ≤ D v/D y ∧ D v/D y ≤ _
  rw [← Real.log_le_log_iff (Real.rpow_pos_of_pos (div_pos hv hy) _) (div_pos (hD v hv) (hD y hy)),
    ← Real.log_le_log_iff (div_pos (hD v hv) (hD y hy)) (Real.rpow_pos_of_pos (div_pos hv hy) _),
    Real.log_rpow (div_pos hv hy), Real.log_rpow (div_pos hv hy), Real.log_div hv.ne' hy.ne',
    Real.log_div (hD v hv).ne' (hD y hy).ne']
  dsimp only [D]
  constructor <;> nlinarith

end Muskat.Proof.CornerChart
