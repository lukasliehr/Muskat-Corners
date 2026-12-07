module

public import Muskat.One.LogDivergence

@[expose] public section

/-! # The terminal potential has infinite vertical accumulation -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem CornerChart.vertical_accumulation_lower {S : OneFluid} {x₀ mL mR : ℝ} (C : CornerChart (S.f 0) x₀)
    (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ c > 0, ∃ Y > 0, ∀ {t y : ℝ}, 0 ≤ t → 0 < y → y ≤ Y →
      ENNReal.ofReal c*(∫⁻ v in Ioo 0 y, ENNReal.ofReal (rayLoad S C.F t v*C.rayWeight v)) ≤
        accumulation (potential S.p t) (apex (S.f 0) x₀) (C.rayDepth y) := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨a,ha,_,_,r,hr,H⟩ := C.vertical_ray_comparison hL hs
  obtain ⟨_,_,K,hK,r',hr',H'⟩ := C.rayRadius_comparable hL.continuous hs
  let L' := 1+(C.slopeBound:ℝ)
  have hl : 0 < L' := by dsimp [L']; positivity
  let c := a/(K*L')
  refine ⟨c,by dsimp [c]; positivity,min r r',lt_min hr hr',?_⟩
  intro t y ht hy hyY
  let p := witness S t
  let A := sample (apex (S.f 0) x₀)
  let u (r : ℝ) := p (A r)/r^3
  let D (v : ℝ) := deriv C.F (-(v:ℂ)*Complex.I)
  have hP := H p (witness_continuous S _) (witness_nonneg S t) (witness_harmonic_initial S ht)
    (witness_cone_mono S hL ht)
  let d := C.rayDepth
  have hd0 : d 0 = 0 := by simp [d,CornerChart.rayDepth]
  have hpos (v : ℝ) (hv : 0 < v) : 0 < (D v).re := C.deriv_re _ (by simpa)
  have hchange : (∫⁻ r in Ioo 0 (d y), ENNReal.ofReal (u r)) =
      ∫⁻ v in Ioo 0 y, ENNReal.ofReal ((D v).re*u (d v)) := by
    have him := C.rayDepth_continuous.continuousOn.image_Ioo_of_strictMonoOn hy.le
      (C.rayDepth_strictMono.mono (fun x hx => hx.1))
    change d '' Ioo 0 y = Ioo (d 0) (d y) at him
    rw [hd0] at him
    rw [← him,lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      (fun v (hv : v ∈ Ioo 0 y) => (C.rayDepth_deriv hv.1).hasDerivWithinAt)
      (C.rayDepth_strictMono.monotoneOn.mono (fun _ hx => hx.1.le))]
    apply setLIntegral_congr_fun measurableSet_Ioo
    intro v hv
    exact (ENNReal.ofReal_mul (hpos v hv.1).le).symm
  have hp : potential S.p t = p := funext (fun z => (witness_eq_potential S ht z).symm)
  rw [hp]
  change _ ≤ ∫⁻ r in Ioo 0 (d y), ENNReal.ofReal (u r)
  rw [hchange,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro v hv
  rw [← ENNReal.ofReal_mul (show 0 ≤ c by dsimp [c]; positivity)]
  apply ENNReal.ofReal_le_ofReal
  let R := C.rayRadius v
  let W := p (pressureRay C.F v)
  have hR : 0 < R := C.rayRadius_positive hv.1
  have hd : 0 < d v := (C.rayDepth_covers hv.1).1
  have hreal := hpos v hv.1
  have hbound := (H' v hv.1 (hv.2.le.trans (hyY.trans (min_le_right ..)))).2
  have hD : ‖D v‖ ≤ L'*(D v).re := by
    have HH := C.deriv_slope (-(v:ℂ)*Complex.I) (by simpa using hv.1)
    have h := Complex.norm_le_abs_re_add_abs_im (D v)
    rw [abs_of_pos hreal] at h
    change |(D v).im| ≤ _ at HH
    dsimp [L']; linarith
  have hW : 0 ≤ W := witness_nonneg S t _
  have hx := (hP v hv.1 (hv.2.le.trans (hyY.trans (min_le_left ..)))).1
  change a*W ≤ p (A (d v)) at hx
  have hR' : R/(K*v*L') ≤ (D v).re := by
    rw [div_le_iff₀ (mul_pos (mul_pos hK hv.1) hl)]
    change R ≤ K*(v*‖D v‖) at hbound
    nlinarith only [hbound,mul_le_mul_of_nonneg_left hD (mul_nonneg hK.le hv.1.le)]
  change c*((potential S.p t (pressureRay C.F v)/v)*(R^2)⁻¹) ≤ (D v).re*(p (A (d v))/(d v)^3)
  rw [hp]
  calc
    _ = R/(K*v*L')*(a*W/R^3) := by change c*(W/v*(R^2)⁻¹) = _; dsimp [c]; field_simp [hR.ne',hv.1.ne',hl.ne',hK.ne']
    _ ≤ _ := mul_le_mul hR' (div_le_div₀ ((mul_nonneg ha.le hW).trans hx) hx (pow_pos hd _)
      (pow_le_pow_left₀ hd.le (C.rayRadius_bounds hv.1).1 3)) (by positivity) hreal.le

theorem ContactEstimate.terminal_potential_accumulation {S : OneFluid} {x₀ mL mR : ℝ}
    (C : CornerChart (S.f 0) x₀) (hC : IsPressureCoordinate S x₀ C.F) (E : ContactEstimate S x₀ C.F)
    (hs : InitialSides (S.f 0) x₀ mL mR) (hT : 0 < S.releaseTime x₀) {R : ℝ} (hR : 0 < R) :
    accumulation (potential S.p (S.releaseTime x₀)) (apex (S.f 0) x₀) R = ⊤ := by
  let T := S.releaseTime x₀
  let c := apex (S.f 0) x₀
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨A,hA⟩ := S.bounded
  have hi (y : ℝ) (hy : 0 < y) : scaleIntegral C.F c y < ⊤ :=
    (C.accumulation_iff_scaleIntegral (S.pressure 0 le_rfl) hC.2.2.2.2 hL hA hs hR hy).mp
      (contactNecessary S hs hT hR (witness_zero_at_release S _))
  obtain ⟨a,ha,Y,hY,H⟩ := C.vertical_accumulation_lower hs
  have hlim := C.rayDepth_continuous.continuousAt (x := 0)
  have hz : C.rayDepth 0 = 0 := by simp [CornerChart.rayDepth]
  obtain ⟨y,hy,hyY,hys,hyd⟩ : ∃ y > 0, y ≤ Y ∧ y ≤ E.scale ∧ C.rayDepth y ≤ R := by
    have p : ∀ᶠ y in 𝓝[>] (0:ℝ), 0<y ∧ y<Y ∧ y<E.scale ∧ C.rayDepth y < R := by
      filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY),
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds E.scale_pos),mem_nhdsWithin_of_mem_nhds (hlim (Iio_mem_nhds (hz.trans_lt hR)))] with y hy h₁ h₂ h₃
      exact ⟨hy,h₁,h₂,h₃⟩
    obtain ⟨y,hy,h₁,h₂,h₃⟩ := p.exists; exact ⟨y,hy,h₁.le,h₂.le,h₃.le⟩
  let D := 2*(1+C.slopeBound:ℝ)^2
  have hd : 0 < D := by dsimp [D]; positivity
  let k := E.threshold/D
  have hk : 0 < k := div_pos E.threshold_pos hd
  have lower (x : ℝ) (hx : x ∈ Ioo 0 y) : k * (C.rayWeight x/C.rayPrimitive x) ≤ rayLoad S C.F T x*C.rayWeight x := by
    have hx₂ : 0 < 2*x := by linarith [hx.1]
    have h := E.terminal_lower hT ⟨hx.1,hx.2.le.trans hys⟩ (hi _ hx₂)
    rw [← C.rayPrimitive_eq hx₂.le] at h
    have H₁ : C.rayPrimitive (2*x) ≤ D*C.rayPrimitive x := C.rayPrimitive_double hx.1 (hi _ hx₂)
    have h' := mul_le_mul_of_nonneg_left H₁ (hT.le.trans (time_le_rayRatio S hT.le hC hx.1))
    have hpos := C.rayPrimitive_pos hx.1 (hi _ hx.1)
    have hz : k/C.rayPrimitive x ≤ rayLoad S C.F T x := by
      rw [div_le_iff₀ hpos]
      dsimp [k]; rw [div_le_iff₀ hd]
      change _ ≤ rayLoad S C.F T x * _ at h
      change rayLoad S C.F T x * C.rayPrimitive (2*x) ≤ rayLoad S C.F T x * (D*C.rayPrimitive x) at h'
      nlinarith only [h,h']
    exact (by ring : k*(C.rayWeight x/C.rayPrimitive x) = k/C.rayPrimitive x*C.rayWeight x) ▸
      mul_le_mul_of_nonneg_right hz (inv_nonneg.mpr (sq_nonneg _))
  have inf : (∫⁻ x in Ioo 0 y, ENNReal.ofReal (rayLoad S C.F T x*C.rayWeight x)) = ⊤ := by
    apply top_le_iff.mp
    calc
      ⊤ = ENNReal.ofReal k*(∫⁻ x in Ioo 0 y, ENNReal.ofReal (C.rayWeight x/C.rayPrimitive x)) := by
        rw [C.logarithmic_weight_diverges hy hi,ENNReal.mul_top (ENNReal.ofReal_pos.mpr hk).ne']
      _ ≤ _ := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        apply setLIntegral_mono' measurableSet_Ioo
        intro x hx; rw [← ENNReal.ofReal_mul hk.le]; exact ENNReal.ofReal_le_ofReal (lower x hx)
  have hh := H hT.le hy hyY
  rw [inf,ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha).ne'] at hh
  exact top_le_iff.mp (hh.trans (lintegral_mono_set (Ioo_subset_Ioo_right hyd)))

end Muskat.Proof
