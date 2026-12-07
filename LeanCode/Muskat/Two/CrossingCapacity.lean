module

public import Muskat.Two.CircleCapacity
public import Muskat.Two.DilatedEnergy

@[expose] public section

/-! # A normalized energy lower bound from two crossing continua -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof Real
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Two

/-- Two sets with values zero and one which cross all circles of a fixed
annulus force a definite Dirichlet energy. The bound is independent of
the positions of their centers in the unit disk. -/
theorem crossing_capacity : ∃ c > 0, ∀ {w : ℂ → ℝ} {D : ℂ → ℂ},
    WeakSpatialGradient w D → Continuous w → ∀ {y : ℂ}, ‖y‖ ≤ 1 →
    (∀ r ∈ Icc (1/2:ℝ) 1, ∃ z ∈ sphere (0:ℂ) r, w z=0) →
    (∀ r ∈ Icc (1/2:ℝ) 1, ∃ z ∈ sphere y r, w z=1) →
    c ≤ diskEnergy D 0 4 := by
  let B := ringCost 1
  have hB : 0 < B := by dsimp [B,ringCost]; positivity
  let c := π/(8*B*2052)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,?_⟩
  intro w D hw cw y hy hzero hone
  let m := diskMean w 0 4
  let v (z : ℂ) := (w z-m)/(1/2)
  let G (z : ℂ) := ((1/2:ℝ)⁻¹) • D z
  have hv : WeakSpatialGradient v G := hw.normalize m (1/2)
  have cv : Continuous v := (cw.sub continuous_const).div_const _
  obtain ⟨x,hx,hit⟩ : ∃ x : ℂ, ‖x‖ ≤ 1 ∧ ∀ r ∈ Icc (1/2:ℝ) 1, ∃ z ∈ sphere x r, 1 ≤ |v z| := by
    rcases le_total m (1/2) with h | h
    · refine ⟨y,hy,?_⟩
      intro r hr
      obtain ⟨z,hz,he⟩ := hone r hr
      refine ⟨z,hz,?_⟩
      have hh := le_abs_self (v z)
      dsimp [v] at hh ⊢
      rw [he] at hh ⊢; linarith
    · refine ⟨0,by norm_num,?_⟩
      intro r hr
      obtain ⟨z,hz,he⟩ := hzero r hr
      refine ⟨z,hz,?_⟩
      have hh := neg_le_abs (v z)
      dsimp [v] at hh ⊢
      rw [he] at hh ⊢; linarith
  have H := circle_hit_energy hv cv x (by norm_num : (0:ℝ)<1/2) (by norm_num : (1/2:ℝ)≤1) hit
  let K := closedBall (0:ℂ) 4
  have hK : IsCompact K := isCompact_closedBall _ _
  have sub : closedBall x 1 ⊆ K := closedBall_subset_closedBall' (by rw [dist_zero_right]; linarith)
  have E := hw.diskPoincare 0 (by norm_num : (0:ℝ)<4)
  change (∫ z in K,(w z-m)^2) ≤ 32*4^2*diskEnergy D 0 4 at E
  have hval : (∫ z in closedBall x 1, v z^2) ≤ 4*(∫ z in K,(w z-m)^2) := by
    have H := setIntegral_mono_set ((cv.pow 2).continuousOn.integrableOn_compact (μ := (volume : Measure ℂ)) hK)
      (ae_of_all _ fun z => sq_nonneg (v z)) sub.eventuallyLE
    have eq (z : ℂ) : v z^2=4*(w z-m)^2 := by dsimp [v]; ring
    change (∫ z in closedBall x 1, v z^2) ≤ ∫ z in K, v z^2 at H
    simp_rw [eq,integral_const_mul] at H ⊢
    exact H
  have hEG : diskEnergy G x 1 ≤ 4*diskEnergy D 0 4 := by
    have eq (z : ℂ) : energyDensity G z = 4*energyDensity D z := by
      simp [energyDensity,G,Complex.real_smul,Complex.mul_re,Complex.mul_im]; ring
    unfold diskEnergy; simp_rw [eq,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (local_energy_integrable (hw.1 K hK).2)
      (ae_of_all _ (energyDensity_nonneg D)) sub.eventuallyLE) (by norm_num)
  apply (div_le_iff₀ (show 0<8*B*2052 by positivity)).mpr
  change _ ≤ B*_ at H
  have h₁ := mul_le_mul_of_nonneg_left (add_le_add hval hEG) hB.le
  nlinarith only [H,h₁,mul_le_mul_of_nonneg_left E hB.le]

/-- In dimension two the energy of the gradient is invariant under a
source translation and dilation. -/
theorem diskEnergy_zoom_at (D : ℂ → ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r) (R : ℝ) :
    diskEnergy (fun z => r • D (zoom c r z)) 0 R = diskEnergy D c (r*R) := by
  let K := closedBall c (r*R)
  let B := closedBall (0:ℂ) R
  have he (z : ℂ) : zoom c r z ∈ K ↔ z ∈ B := by
    simp only [K,B,mem_closedBall_iff_norm,zoom,add_sub_cancel_left,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hr,
      mul_le_mul_iff_right₀ hr]
  have hi (z : ℂ) : K.indicator (energyDensity D) (zoom c r z) = B.indicator (fun z => energyDensity D (zoom c r z)) z := by
    by_cases hz : z ∈ B <;> simp [hz,he]
  have H := zoom_integral c hr (K.indicator (energyDensity D))
  simp_rw [hi] at H
  rw [integral_indicator isClosed_closedBall.measurableSet,integral_indicator isClosed_closedBall.measurableSet] at H
  have hx (z : ℂ) : energyDensity (fun z => r • D (zoom c r z)) z = r^2*energyDensity D (zoom c r z) := by
    simp [energyDensity,Complex.real_smul,Complex.mul_re,Complex.mul_im]; ring
  unfold diskEnergy; simp_rw [hx,integral_const_mul]
  change r^2*(∫ z in B, energyDensity D (zoom c r z)) = _
  rw [H,← mul_assoc,mul_inv_cancel₀ (sq_pos_of_pos hr).ne',one_mul]

end Muskat.Two
