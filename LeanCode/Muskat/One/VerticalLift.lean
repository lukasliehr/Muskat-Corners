module

public import Muskat.One.RecoveryGeometry
public import Muskat.One.ScaledReflection

@[expose] public section

/-! Scale control of the inverse chart on vertical fibres above the graph. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate

namespace Muskat.Proof.CornerChart

variable {x₀ : ℝ} {S : OneFluid} (C : CornerChart (S.f 0) x₀)

/-- The inverse parameter radius is at most Q times the original boundary parameter
throughout a comparable physical ball, uniformly over all small outer scales. -/
theorem inverse_parameter_radius (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ}
    (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ Q ≥ 1, ∃ Y > 0, ∀ {y u : ℝ}, 0 < y → y ≤ Y → 0 < |u| → |u| ≤ 1 →
      ∀ w : ℂ, w.im ≤ 0 → ‖C.scaledMap y w‖ ≤ 2*‖C.scaledMap y u‖ → ‖w‖ ≤ Q*|u| := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨k,hk,r₁,hr₁,hl⟩ := C.halfPlane_radius_lower hL hH hs (S.pressure 0 le_rfl) hC.2.2.2.2
  obtain ⟨A,hA,r₂,hr₂,hu⟩ := C.halfDisk_radius_upper hL.continuous hs
  obtain ⟨γ,hγ,B,hB,r₃,hr₃,hdec⟩ := C.rayRadius_decay hL.continuous hs
  let r := min r₁ r₃
  have hr : 0 < r := lt_min hr₁ hr₃
  obtain ⟨d,hd,hinv⟩ := Metric.continuousAt_iff.mp (C.F.symm.continuous.continuousAt (x := C.F 0)) r hr
  obtain ⟨y₀,hy₀,hf⟩ := Metric.continuousAt_iff.mp (C.F.continuous.continuousAt (x := 0)) (d/3) (by positivity)
  have hc : Continuous (fun t : ℝ => 2*A*B*t^γ) := continuous_const.mul (Real.continuous_rpow_const hγ.le)
  have hz : 2*A*B*(0:ℝ)^γ < k := by simpa [Real.zero_rpow hγ.ne'] using hk
  obtain ⟨η,hη,Hη⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hz))
  let θ := min η (1/2)
  have hθ : 0 < θ := lt_min hη (by norm_num)
  have hθ' : θ ≤ 1 := (min_le_right ..).trans (by norm_num)
  refine ⟨1/θ,(one_le_div hθ).mpr hθ',min (y₀/2) r₂,lt_min (half_pos hy₀) hr₂,?_⟩
  intro y u hy hy' hu' hu₁ w hwi himg
  let p := (y:ℂ)*w
  let v := (y:ℂ)*(u:ℂ)
  have hp : ‖p‖ = y*‖w‖ := by simp [p,abs_of_pos hy]
  have hv : ‖v‖ = y*|u| := by simp [v,abs_of_pos hy]
  have hvp : 0 < ‖v‖ := hv ▸ mul_pos hy hu'
  have hvy : ‖v‖ ≤ y := hv ▸ mul_le_of_le_one_right hy.le hu₁
  have hpi : p.im ≤ 0 := by simp [p,Complex.mul_im,mul_nonpos_of_nonneg_of_nonpos hy.le hwi]
  simp only [C.scaledMap_norm hy] at himg
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (C.rayRadius_positive hy)] at himg
  change ‖C.F p-C.F 0‖ ≤ 2*‖C.F v-C.F 0‖ at himg
  have hvd := hf (x := v) (show dist v 0 < y₀ by rw [dist_zero_right]; linarith [hy'.trans (min_le_left ..)])
  rw [dist_eq_norm] at hvd
  have hpr : ‖p‖ < r := by
    have H := hinv (x := C.F p) (show dist (C.F p) (C.F 0) < d by rw [dist_eq_norm]; linarith)
    simpa using H
  have hUp := hu ‖v‖ hvp (hvy.trans (hy'.trans (min_le_right ..))) v (by simp [v,Complex.mul_im]) le_rfl
  by_contra! hbig
  have hh : θ*‖p‖ > ‖v‖ := by
    have HH : |u| < ‖w‖*θ := (div_lt_iff₀ hθ).mp (by simpa only [one_div,inv_mul_eq_div] using hbig)
    rw [hp,hv]; nlinarith [mul_lt_mul_of_pos_left HH hy]
  have hpv : ‖v‖ ≤ ‖p‖ := hh.le.trans (mul_le_of_le_one_left (norm_nonneg p) hθ')
  have hpp := hvp.trans_le hpv
  have ht : ‖v‖/‖p‖ < θ := (div_lt_iff₀ hpp).mpr hh
  have Hθ := Hη (show ‖v‖/‖p‖ ∈ closedBall (0:ℝ) η by
    rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_nonneg (div_nonneg hvp.le hpp.le)]
    exact ht.le.trans (min_le_left ..))
  change 2*A*B*(‖v‖/‖p‖)^γ < k at Hθ
  have H₁ := hl p hpi hpp (hpr.le.trans (min_le_left ..))
  have H₂ := hdec ‖v‖ ‖p‖ hvp hpv (hpr.le.trans (min_le_right ..))
  have hpos := C.rayRadius_positive hpp
  nlinarith only [H₁,himg,mul_le_mul_of_nonneg_left hUp (by norm_num : (0:ℝ)≤2),
    mul_le_mul_of_nonneg_left H₂ (show 0≤2*A by positivity),mul_lt_mul_of_pos_right Hθ hpos]

/-- Every physical vertical segment of length up to its boundary radius lifts to the
upper parameter half-plane, with the same uniform radius control. -/
theorem vertical_lift_control (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ}
    (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ Q ≥ 1, ∃ Y > 0, ∀ {y u : ℝ} (hy : 0 < y), y ≤ Y → 0 < |u| → |u| ≤ 1 →
      let P := C.scaledMap y (u:ℂ)
      ∀ t : ℝ, 0 < t → t ≤ ‖P‖ → ∃ w : ℂ, 0 < w.im ∧ ‖w‖ ≤ Q*|u| ∧
        (C.scaledChart hy).reflectedMap w = P + (t:ℂ)*Complex.I := by
  obtain ⟨Q,hQ,Y,hY,H⟩ := C.inverse_parameter_radius hC hs
  refine ⟨Q,hQ,Y,hY,?_⟩
  intro y u hy hyy hu hu' P t ht ht'
  let D := C.scaledChart hy
  let G := rescaleGraph (S.f 0) (C.F 0) (C.rayRadius y)
  have hP : P.im = G P.re := by simpa only [D,C.scaledChart_apply hy] using D.real_boundary u
  let p := P - (t:ℂ)*Complex.I
  have hpin : p ∈ below G := by change p.im < G p.re; simpa [p,hP] using (sub_lt_self (G P.re) ht)
  have hbij := scaledMap_bijOn hC hy
  rw [← C.tip] at hbij
  obtain ⟨v,hv,heq⟩ := hbij.surjOn hpin
  change C.scaledMap y v = p at heq
  have hN : ‖C.scaledMap y v‖ ≤ 2*‖P‖ := by
    rw [heq]
    have hn := norm_sub_le P ((t:ℂ)*Complex.I)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,Complex.norm_I,mul_one] at hn
    dsimp [p]; linarith
  refine ⟨conj v,neg_pos.mpr hv,(Complex.norm_conj v) ▸ H hy hyy hu hu' v hv.le hN,?_⟩
  change graphReflection G (D.F (conj (conj v))) = _
  rw [starRingEnd_self_apply,C.scaledChart_apply hy,heq]
  apply Complex.ext <;> simp [graphReflection,p,Complex.add_im,Complex.sub_im,← hP] <;> ring

end Muskat.Proof.CornerChart
