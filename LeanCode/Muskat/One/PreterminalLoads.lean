module

public import Muskat.One.ContactEstimate

@[expose] public section

/-! # Propagation of finite loads up to the open release endpoint -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem uniform_contact_product {S : OneFluid} {x₀ mL mR T : ℝ} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) (hs : InitialSides (S.f 0) x₀ mL mR)
    (hT : 0 < T) (hz : witness S T (apex (S.f 0) x₀) = 0) :
    ∃ B > 0, ∃ Y > 0, ∀ y ∈ Ioc 0 Y,
      let I := scaleIntegral C.F (apex (S.f 0) x₀) (2*y)
      I < ⊤ ∧ rayLoad S C.F T y * I.toReal ≤ B := by
  obtain ⟨c,hc,r,hr,H⟩ := C.contact_integral_ray_bound hs hC
  refine ⟨4/c,by positivity,r/2,half_pos hr,?_⟩
  intro y hy I
  have hy' : 0 < 2*y := by linarith [hy.1]
  have h := H T hT hz (2*y) hy' (by linarith [hy.2])
  change ENNReal.ofReal c * I ≤ ENNReal.ofReal (rayLoad S C.F T (2*y))⁻¹ at h
  have hfin : I < ⊤ := by
    by_contra! htop
    rw [top_le_iff.mp htop,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.mp h)
  have hR : 0 < rayLoad S C.F T (2*y) := hT.trans_le (time_le_rayRatio S hT.le hC hy')
  have hp := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal (inv_nonneg.mpr hR.le)] at hp
  have hd := rayRatio_doubling S hT.le hC hy.1
  change rayLoad S C.F T y ≤ 4*rayLoad S C.F T (2*y) at hd
  refine ⟨hfin,(le_div_iff₀ hc).mpr ?_⟩
  rw [← one_div,le_div_iff₀ hR] at hp
  nlinarith only [mul_le_mul_of_nonneg_right hd (mul_nonneg (ENNReal.toReal_nonneg (a := I)) hc.le),
    mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤4)]

theorem rayLoad_convex (S : OneFluid) (F : ℂ → ℂ) {y : ℝ} (hy : 0 < y) :
    ConvexOn ℝ (Ici 0) (fun t => rayLoad S F t y) := by
  refine ⟨convex_Ici _,?_⟩
  intro s hs t ht a b ha hb hab
  have h := (potential_convex S (pressureRay F y)).2 hs ht ha hb hab
  simp only [smul_eq_mul] at h ⊢
  unfold rayLoad
  exact (div_le_div_of_nonneg_right h hy.le).trans_eq (by ring)

theorem ContactEstimate.preterminal_finite {S : OneFluid} {x₀ mL mR : ℝ} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) (E : ContactEstimate S x₀ C.F)
    (hs : InitialSides (S.f 0) x₀ mL mR) (hT : 0 < S.releaseTime x₀) :
    ∀ t ∈ Ico 0 (S.releaseTime x₀), loadFactor S C.F t < ⊤ := by
  let T := S.releaseTime x₀
  let I (y : ℝ) := (scaleIntegral C.F (apex (S.f 0) x₀) (2*y)).toReal
  obtain ⟨B,hB,Y,hY,H⟩ := uniform_contact_product C hC hs hT (witness_zero_at_release S x₀)
  let δ := min (E.threshold/(2*B)) (1/2)
  have hδ : 0 < δ := lt_min (div_pos E.threshold_pos (by positivity)) (by norm_num)
  have hδ₁ : δ ≤ 1/2 := min_le_right ..
  have hδB : δ*B ≤ E.threshold/2 := by
    have H := (le_div_iff₀ (show 0 < 2*B by positivity)).mp (min_le_left (E.threshold/(2*B)) (1/2))
    dsimp [δ]; linarith
  have htail : Tendsto I (𝓝[>] 0) (𝓝 0) := by
    have h₀ := inverseRadius_tail C (r := 2*Y) (by linarith) (H Y ⟨hY,le_rfl⟩).1
    apply h₀.comp (tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩)
    · have H : ContinuousAt (fun y : ℝ => 2*y) 0 := by fun_prop
      simpa only [mul_zero] using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
      exact mul_pos (by norm_num : (0:ℝ)<2) hy
  have step (s : ℝ) (hs₀ : 0 ≤ s) (hfin : loadFactor S C.F s < ⊤) :
      loadFactor S C.F ((1-δ)*s+δ*T) < ⊤ := by
    let M := (loadFactor S C.F s).toReal
    have hM : 0 ≤ M := ENNReal.toReal_nonneg
    have hsmall : ∀ᶠ y in 𝓝[>] (0:ℝ), M*I y < E.threshold/2 := by
      exact (by simpa only [mul_zero] using htail.const_mul M : Tendsto (fun y => M*I y) (𝓝[>] 0) (𝓝 0)).eventually_lt_const
        (half_pos E.threshold_pos)
    have hgood : ∀ᶠ y in 𝓝[>] (0:ℝ), 0<y ∧ y<Y ∧ y<E.scale ∧ M*I y<E.threshold/2 := by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds E.scale_pos),hsmall] with y hy h₁ h₂ h₃
      exact ⟨hy,h₁,h₂,h₃⟩
    obtain ⟨y,hy,hyY,hys,hMI⟩ := hgood.exists
    have H' := H y ⟨hy,hyY.le⟩
    have cv := (rayLoad_convex S C.F hy).2 (show s ∈ Ici (0:ℝ) from hs₀) (show T ∈ Ici (0:ℝ) from hT.le)
      (show 0 ≤ 1-δ by linarith) hδ.le (by ring)
    simp only [smul_eq_mul] at cv
    have hS : rayLoad S C.F s y ≤ M := (ENNReal.ofReal_le_iff_le_toReal hfin.ne).mp (ray_load_le S C.F s hy)
    have hS' : 0 ≤ rayLoad S C.F s y := hs₀.trans (time_le_rayRatio S hs₀ hC hy)
    have hI : 0 ≤ I y := ENNReal.toReal_nonneg
    apply E.finite hC (add_nonneg (mul_nonneg (by linarith) hs₀) (mul_nonneg hδ.le hT.le)) ⟨hy,hys.le⟩ H'.1
    change rayLoad S C.F ((1-δ)*s+δ*T) y*I y ≤ E.threshold
    have hb' : rayLoad S C.F T y*I y ≤ B := H'.2
    exact (mul_le_mul_of_nonneg_right cv hI).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hb' hδ.le,hδB,hMI,
        mul_le_mul_of_nonneg_right hS hI,mul_nonneg (mul_nonneg hδ.le hS') hI])
  let s (n : ℕ) := T*(1-(1-δ)^n)
  have hs₀ (n : ℕ) : 0 ≤ s n := mul_nonneg hT.le (sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)))
  have iter (n : ℕ) : loadFactor S C.F (s n) < ⊤ := by
    induction n with
    | zero => simp [s,loadFactor,potential]
    | succ n ih =>
      have he : s (n+1) = (1-δ)*s n+δ*T := by dsimp [s]; rw [pow_succ]; ring
      rw [he]; exact step _ (hs₀ _) ih
  have hlim : Tendsto s atTop (𝓝 T) := by
    have H := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ 1-δ by linarith) (show 1-δ < 1 by linarith)
    simpa [s] using (H.const_sub 1).const_mul T
  intro t ht
  have late : ∀ᶠ n in atTop, t < s n := hlim (Ioi_mem_nhds ht.2)
  obtain ⟨n,hn⟩ := late.exists
  exact lt_of_le_of_lt (loadFactor_mono S C.F ht.1 (hs₀ n) (le_of_lt (show t < s n from hn))) (iter n)

end Muskat.Proof
