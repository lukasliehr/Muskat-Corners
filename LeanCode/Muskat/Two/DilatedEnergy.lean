module

public import Muskat.Two.HydraulicEstimates

@[expose] public section

/-! Quadratic energy of the deviation from a constant field after a
planar blowdown, and identification of weak limits with zero residual. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem zoom_disk_integral {r : ℝ} (hr : 0 < r) (R : ℝ) (f : ℂ → ℝ) :
    (∫ z in closedBall (0:ℂ) R, f (zoom 0 r z)) = (r^2)⁻¹*(∫ z in closedBall (0:ℂ) (r*R), f z) := by
  let K := closedBall (0:ℂ) R
  let B := closedBall (0:ℂ) (r*R)
  have he (z : ℂ) : zoom 0 r z ∈ B ↔ z ∈ K := by
    simp only [B,K,mem_closedBall_zero_iff,zoom,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos hr,mul_le_mul_iff_right₀ hr]
  have hi (z : ℂ) : B.indicator f (zoom 0 r z) = K.indicator (fun z => f (zoom 0 r z)) z := by
    by_cases hz : z ∈ K
    · rw [indicator_of_mem ((he z).mpr hz),indicator_of_mem hz]
    · rw [indicator_of_notMem (fun hz' => hz ((he z).mp hz')),indicator_of_notMem hz]
  simpa only [hi,integral_indicator (s := K) measurableSet_closedBall,integral_indicator (s := B) measurableSet_closedBall]
    using zoom_integral 0 hr (B.indicator f)

theorem diskEnergy_zoom {r : ℝ} (hr : 0 < r) (R : ℝ) (D : ℂ → ℂ) :
    diskEnergy (fun z => D (zoom 0 r z)) 0 R = (r^2)⁻¹*diskEnergy D 0 (r*R) :=
  zoom_disk_integral hr R (energyDensity D)

theorem scaled_residual_estimate {G : ℂ → ℂ} {b C a : ℝ}
    (hB : ∀ R ≥ 1, diskEnergy (G-horizontalField b) 0 R ≤ C*R^(2*a)) {r R : ℝ} (hr : 1 ≤ r) (hR : 1 ≤ R) :
    diskEnergy (fun z => G (zoom 0 r z)-b) 0 R ≤ (C*R^(2*a))*r^(2*a-2) := by
  have hp := zero_lt_one.trans_le hr
  change diskEnergy (fun z => (G-horizontalField b) (zoom 0 r z)) 0 R ≤ _
  rw [diskEnergy_zoom hp]
  apply le_trans (mul_le_mul_of_nonneg_left (hB (r*R) (one_le_mul_of_one_le_of_one_le hr hR)) (by positivity))
  rw [Real.mul_rpow hp.le (zero_le_one.trans hR),Real.rpow_sub hp,Real.rpow_two]
  ring_nf
  rfl

theorem WeakLocally.ae_zero_of_energy {f : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (h : WeakLocally f G)
    (hD : ∀ n K, IsCompact K → MemLp (f n) 2 (volume.restrict K))
    (hlim : ∀ R ≥ 1, Tendsto (fun n => diskEnergy (f n) 0 R) atTop (𝓝 0)) : ∀ᵐ z : ℂ, G z = 0 := by
  have he (R : ℝ) (hR : 1 ≤ R) : ∀ᵐ z ∂volume.restrict (closedBall (0:ℂ) R), G z = 0 := by
    let K := closedBall (0:ℂ) R
    let hK := isCompact_closedBall (0:ℂ) R
    have H : (∫ z in K, ‖G z‖^2) ≤ 0 := by
      apply le_of_forall_gt_imp_ge_of_dense
      intro ε hε
      apply h.energy_le_eventually hK (fun n => hD n K hK)
      simpa only [diskEnergy,energyDensity_norm,K] using ((hlim R hR).eventually_lt_const hε).mono (fun n hn => hn.le)
    have hh := (integral_eq_zero_iff_of_nonneg (μ := volume.restrict K) (f := fun z => ‖G z‖^2)
      (fun z => sq_nonneg _) ((h K hK).1.integrable_norm_pow (p := 2) (by norm_num))).mp
      (le_antisymm H (integral_nonneg (fun z => sq_nonneg _)))
    filter_upwards [hh] with z hz
    simpa only [Pi.zero_apply,sq_eq_zero_iff,norm_eq_zero] using hz
  have hf (n : ℕ) : ∀ᵐ z ∂volume.restrict (closedBall (0:ℂ) n), G z = 0 :=
    (ae_mono (Measure.restrict_mono (closedBall_subset_closedBall (le_max_left (n:ℝ) 1)) le_rfl)) (he _ (le_max_right ..))
  simpa only [iUnion_closedBall_nat,Measure.restrict_univ] using
    (ae_restrict_iUnion_iff (μ := (volume : Measure ℂ)) (fun n : ℕ => closedBall (0:ℂ) n) (fun z => G z = 0)).mpr hf

end Muskat.Two
