module

public import Mathlib

@[expose] public section

/-! # The real symmetric trace form on a punctured boundary

The normalization is that of the lower half-plane Poisson kernel. The
diagonal of ℝ × ℝ is null; all quotients are ordinary real quotients.
-/
set_option autoImplicit false
noncomputable section
open Classical Set MeasureTheory Filter Real
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

def traceKernel (f g : ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  (f z.1 - f z.2) * (g z.1 - g z.2) / (z.1 - z.2) ^ 2

def traceMoment (g : ℝ → ℝ) : ℝ := ∫ u, g u / u^2

def tracePairing (f g : ℝ → ℝ) : ℝ :=
  (∫ z, traceKernel f g z ∂volume.prod volume) / (2 * π)

theorem cauchyWeight_integrable (K : Set ℝ) (hK : IsCompact K) :
    Integrable (fun z : ℝ × ℝ =>
      (K.indicator 1 z.1 + K.indicator 1 z.2) * (1 + (z.1 - z.2)^2)⁻¹)
        (volume.prod volume) := by
  let χ : ℝ → ℝ := K.indicator 1
  have hχ : Integrable χ :=
    (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  let k := fun x : ℝ => (1 + x^2)⁻¹
  have hk : Integrable k := integrable_inv_one_add_sq
  have h₁ := (measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (hχ.mul_prod hk)
  have h₂ := (measurePreserving_sub_prod (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (hk.mul_prod hχ)
  change Integrable (fun z : ℝ × ℝ => χ z.1 * k (z.2 - z.1)) _ at h₁
  change Integrable (fun z : ℝ × ℝ => k (z.1-z.2) * χ z.2) _ at h₂
  apply (h₁.add h₂).congr
  filter_upwards with ⟨x,y⟩
  change χ x * k (y-x) + k (x-y) * χ y = (χ x + χ y) * k (x-y)
  rw [show k (y-x) = k (x-y) by dsimp [k]; ring_nf]
  ring

/-- Absolute integrability of the trace form before splitting the two Poisson terms. -/
theorem integrable_traceKernel {f g : ℝ → ℝ} {L J : ℝ≥0}
    (hf : LipschitzWith L f) (hg : LipschitzWith J g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g) :
    Integrable (traceKernel f g) (volume.prod volume) := by
  obtain ⟨A,hA⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨B,hB⟩ := hg.continuous.bounded_above_of_compact_support hgc
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  let C := (L : ℝ)*J + 4*A*B
  have hC : 0 ≤ C := by dsimp [C]; positivity
  let K := tsupport f
  apply ((cauchyWeight_integrable K hfc.isCompact).const_mul C).mono'
  · exact ((((hf.continuous.measurable.comp measurable_fst).sub
      (hf.continuous.measurable.comp measurable_snd)).mul
      ((hg.continuous.measurable.comp measurable_fst).sub
      (hg.continuous.measurable.comp measurable_snd))).div
      ((measurable_fst.sub measurable_snd).pow_const 2)).aestronglyMeasurable
  filter_upwards with ⟨x,y⟩
  have hbound : |traceKernel f g (x,y)| ≤ C * (1+(x-y)^2)⁻¹ := by
    rcases eq_or_ne x y with rfl | hxy
    · simp [traceKernel,hC]
    have h₁ := mul_le_mul (hf.dist_le_mul x y) (hg.dist_le_mul x y)
      (dist_nonneg (x := g x) (y := g y)) (mul_nonneg L.coe_nonneg dist_nonneg)
    simp only [Real.dist_eq] at h₁
    have hsmall : |f x-f y| * |g x-g y| ≤ (L:ℝ)*J*(x-y)^2 := by
      exact h₁.trans_eq (by rw [← sq_abs (x-y)]; ring)
    have hx : |f x-f y| ≤ 2*A := by
      simpa only [← Real.norm_eq_abs] using
        (norm_sub_le (f x) (f y)).trans (by linarith [hA x,hA y])
    have hy : |g x-g y| ≤ 2*B := by
      simpa only [← Real.norm_eq_abs] using
        (norm_sub_le (g x) (g y)).trans (by linarith [hB x,hB y])
    have hlarge := mul_le_mul hx hy (abs_nonneg _) (by positivity)
    change |(f x-f y) * (g x-g y) / (x-y)^2| ≤ _
    rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg (x-y)), ← div_eq_mul_inv]
    apply (div_le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy)) (by positivity)).mpr
    change |f x-f y| * |g x-g y| * (1+(x-y)^2) ≤ C*(x-y)^2
    dsimp [C]
    nlinarith only [hsmall, mul_le_mul_of_nonneg_right hlarge (sq_nonneg (x-y))]
  have hn : 0 ≤ (1+(x-y)^2)⁻¹ := by positivity
  change ‖traceKernel f g (x,y)‖ ≤ C * ((K.indicator 1 x + K.indicator 1 y) * _)
  rw [Real.norm_eq_abs]
  by_cases hx : x ∈ K <;> by_cases hy : y ∈ K
  · simp [hx,hy]
    linarith [mul_nonneg hC hn]
  · simpa [hx,hy] using hbound
  · simpa [hx,hy] using hbound
  · have hfx : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp hx).eq_of_nhds
    have hfy : f y = 0 := (notMem_tsupport_iff_eventuallyEq.mp hy).eq_of_nhds
    simp [traceKernel,hfx,hfy,hx,hy]

theorem tsupport_div_id_subset (f : ℝ → ℝ) :
    tsupport (fun x => f x / x) ⊆ tsupport f := by
  apply closure_mono
  intro x hx h
  exact hx (by simp [h])

/-- Division by the coordinate preserves the compact Lipschitz trace class
when the support is separated from the origin. -/
theorem lipschitz_div_id {f : ℝ → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hfc : HasCompactSupport f) (h₀ : 0 ∉ tsupport f) :
    ∃ C : ℝ≥0, LipschitzWith C (fun x => f x / x) := by
  obtain ⟨δ,hδ,hn⟩ := Metric.eventually_nhds_iff.mp (notMem_tsupport_iff_eventuallyEq.mp h₀)
  have hz (x : ℝ) (hx : |x| < δ) : f x = 0 := hn (by simpa [Real.dist_eq] using hx)
  obtain ⟨A,hA⟩ := hf.continuous.bounded_above_of_compact_support hfc
  have ha := (norm_nonneg _).trans (hA 0)
  let c := (L : ℝ) / δ + A / δ^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨⟨c,hc⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change |f x / x - f y / y| ≤ c * |x-y|
  have hL (u v : ℝ) : |f u - f v| ≤ (L : ℝ) * |u-v| := by
    simpa [Real.dist_eq] using hf.dist_le_mul u v
  have hfar (u v : ℝ) (hv : δ ≤ |v|) :
      |f u / u - f v / v| ≤ c * |u-v| := by
    have hvp : 0 < |v| := hδ.trans_le hv
    have hvn : v ≠ 0 := abs_pos.mp hvp
    by_cases h : |u| < δ
    · have hfv : |f v| ≤ L * |u-v| := by simpa [hz u h] using hL u v
      rw [hz u h, zero_div, zero_sub, abs_neg, abs_div]
      calc
        _ ≤ ((L : ℝ)*|u-v|)/δ := div_le_div₀ (by positivity) hfv hδ hv
        _ ≤ c * |u-v| := by
          rw [show ((L : ℝ)*|u-v|)/δ = (L/δ)*|u-v| by ring]
          dsimp [c]
          rw [add_mul]
          exact le_add_of_nonneg_right (by positivity)
    · have hu : δ ≤ |u| := le_of_not_gt h
      have hup := hδ.trans_le hu
      have hun := abs_pos.mp hup
      have hid : f u / u - f v / v =
          (f u-f v)/u + f v * (v-u)/(u*v) := by field_simp [hun,hvn]; ring
      rw [hid]
      calc
        _ ≤ |(f u-f v)/u| + |f v * (v-u)/(u*v)| := abs_add_le _ _
        _ = |f u-f v| / |u| + |f v| * |u-v| / (|u| * |v|) := by
          rw [abs_div, abs_div, abs_mul, abs_mul, abs_sub_comm v u]
        _ ≤ ((L:ℝ)*|u-v|)/δ + A*|u-v|/δ^2 := by
          apply add_le_add (div_le_div₀ (by positivity) (hL u v) hδ hu)
          apply div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hA v) (abs_nonneg _))
            (sq_pos_of_pos hδ)
          simpa [pow_two] using mul_le_mul hu hv hδ.le hup.le
        _ = c * |u-v| := by dsimp [c]; ring
  by_cases hy : δ ≤ |y|
  · exact hfar x y hy
  by_cases hx : δ ≤ |x|
  · simpa only [abs_sub_comm (f y / y) (f x / x), abs_sub_comm y x] using hfar y x hx
  · simp [hz x (lt_of_not_ge hx), hz y (lt_of_not_ge hy), mul_nonneg hc (abs_nonneg (x-y))]

/-- The weighted trace identity. Its correction is the square of a scalar integral. -/
theorem weighted_trace_identity {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hc : HasCompactSupport g) (h₀ : 0 ∉ tsupport g) :
    tracePairing g (fun x => g x / x^2) =
      tracePairing (fun x => g x / x) (fun x => g x / x) - traceMoment g ^ 2 / (2 * π) := by
  let f := fun x => g x / x
  let h := fun x => f x / x
  have hf₀ : 0 ∉ tsupport f := fun hz => h₀ (tsupport_div_id_subset g hz)
  have hfc : HasCompactSupport f := hc.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset g)
  have hhc : HasCompactSupport h := hfc.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset f)
  obtain ⟨L₁,hf⟩ := lipschitz_div_id hg hc h₀
  obtain ⟨L₂,hh⟩ := lipschitz_div_id hf hfc hf₀
  have hi : Integrable h := hh.continuous.integrable_of_hasCompactSupport hhc
  have H (x : ℝ) : g x / x^2 = h x := by dsimp [h,f]; ring
  have he : ∀ᵐ z : ℝ × ℝ ∂volume.prod volume,
      traceKernel g h z = traceKernel f f z - h z.1 * h z.2 := by
    apply (Measure.ae_prod_iff_ae_ae _).mpr
    · filter_upwards [volume.ae_ne (0:ℝ)] with x hx
      filter_upwards [volume.ae_ne (0:ℝ), volume.ae_ne x] with y hy hxy
      dsimp [traceKernel,h,f]
      field_simp [hx,hy,sub_ne_zero.mpr hxy.symm]
      ring
    · apply measurableSet_eq_fun
      · have mg := hg.continuous.measurable
        have mh : Measurable h := hh.continuous.measurable
        unfold traceKernel
        fun_prop
      · have mf : Measurable f := hf.continuous.measurable
        have mh : Measurable h := hh.continuous.measurable
        unfold traceKernel
        fun_prop
  simp_rw [H]
  unfold tracePairing traceMoment
  simp_rw [H]
  rw [integral_congr_ae he, integral_sub (integrable_traceKernel hf hf hfc hfc) (hi.mul_prod hi),
    integral_prod_mul]
  ring

end Muskat.Proof
