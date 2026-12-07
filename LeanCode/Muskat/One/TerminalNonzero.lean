module

public import Muskat.One.PreterminalLoads
public import Muskat.One.ScalePrimitive
public import Muskat.One.BlowupLimits

@[expose] public section

/-! # The acute terminal profile is nonzero -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

theorem radius_pos {g : ℝ → ℝ} {x : ℝ} (C : CornerChart g x) {y : ℝ} (hy : 0 < y) :
    0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => by
      have H := congrArg Complex.im (C.F.injective h); simp at H; linarith))

/-- Integrated inverse squared radius for a strictly subcritical ray exponent. -/
theorem acute_scale_bound {g : ℝ → ℝ} {x mL mR : ℝ} (C : CornerChart g x) (cg : Continuous g)
    (hs : InitialSides g x mL mR) (ha : opening mL mR < π/2) :
    ∃ B > 0, ∃ Y > 0, ∀ y ∈ Ioc 0 Y, scaleIntegral C.F (apex g x) (2*y) < ⊤ →
      (scaleIntegral C.F (apex g x) (2*y)).toReal * (C.rayRadius y)^2 ≤ B*y := by
  let α := 1+(arctan mR-arctan mL)/π
  have hα : α*π = opening mL mR := by dsimp [α,opening]; field_simp; ring
  have hα' : α < 1/2 := by apply lt_of_mul_lt_mul_right (a := π) _ pi_pos.le; linarith
  let δ := (1/2-α)/2
  let β := α+δ
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hβ : -1 < -2*β := by dsimp [β,δ]; linarith
  obtain ⟨k,hk,K,hK,r,hr,H⟩ := C.rayRadius_powers cg hs hδ
  let M := K*(1/2:ℝ)^(α-δ)
  have hM : 0 < M := mul_pos hK (Real.rpow_pos_of_pos (by norm_num) _)
  let D := 1-2*β
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨2*M^2/(k^2*D),by positivity,r/2,half_pos hr,?_⟩
  intro y hy hfin
  let R := 2*y
  have hR : 0 < R := mul_pos two_pos hy.1
  have hRr : R ≤ r := by change 2*y ≤ r; linarith [hy.2]
  let f := C.rayWeight
  have hi := C.rayWeight_integrable hR hfin
  have intEq : (scaleIntegral C.F (apex g x) R).toReal = ∫ z in 0..R, f z := (C.rayPrimitive_eq hR.le).symm
  have pow2 (z : ℝ) (hz : 0 < z) : z^(2*β) = (z^β)^2 := by rw [show (2:ℝ)*β = β+β by ring,Real.rpow_add hz,pow_two]
  have neg2 (z : ℝ) (hz : 0 < z) : z^(-2*β) = ((z^β)^2)⁻¹ := by rw [neg_mul, Real.rpow_neg hz.le,pow2 z hz]
  let T := R^(2*β)/(k^2*C.rayRadius R^2)
  have hRR := radius_pos C hR
  have hT : 0 < T := by dsimp [T]; positivity
  have bound (z : ℝ) (hz : z ∈ Ioo 0 R) : f z ≤ T*z^(-2*β) := by
    have hb := (le_div_iff₀ hRR).mp (H z R hz.1 hz.2.le hRr).1
    have hl := mul_pos (mul_pos hk (Real.rpow_pos_of_pos (div_pos hz.1 hR) β)) hRR
    apply (inv_anti₀ (sq_pos_of_pos hl) ((sq_le_sq₀ hl.le (radius_pos C hz.1).le).mpr hb)).trans_eq
    dsimp [T]
    rw [Real.div_rpow hz.1.le hR.le,pow2 R hR,neg2 z hz.1]
    field_simp [(Real.rpow_pos_of_pos hR β).ne',(Real.rpow_pos_of_pos hz.1 β).ne']
  have hm := intervalIntegral.integral_mono_on_of_le_Ioo hR.le hi ((intervalIntegral.intervalIntegrable_rpow' hβ).const_mul T) bound
  rw [intervalIntegral.integral_const_mul,integral_rpow (Or.inl hβ), Real.zero_rpow (by linarith : -2*β+1 ≠0),sub_zero] at hm
  have hxy := (div_le_iff₀ hRR).mp (H y R hy.1 (by dsimp [R]; linarith [hy.1]) hRr).2
  have eqY : y/R = 1/2 := by dsimp [R]; field_simp [hy.1.ne']
  rw [eqY] at hxy
  change C.rayRadius y ≤ M*C.rayRadius R at hxy
  have eqT : T * (R ^ (-2*β+1)/(-2*β+1)) = R/(k^2*C.rayRadius R^2*D) := by
    dsimp [T,D]
    rw [Real.rpow_add hR,Real.rpow_one,neg2 R hR,pow2 R hR]
    field_simp [(Real.rpow_pos_of_pos hR β).ne']; ring
  rw [eqT] at hm
  have hbound := mul_le_mul_of_nonneg_right hm (sq_nonneg (C.rayRadius y))
  change (scaleIntegral C.F (apex g x) R).toReal * _ ≤ _
  rw [intEq]
  apply hbound.trans
  calc
    _ ≤ (R/(k^2*C.rayRadius R^2*D))*(M*C.rayRadius R)^2 :=
      mul_le_mul_of_nonneg_left ((sq_le_sq₀ (radius_pos C hy.1).le (by positivity)).mpr hxy) (by positivity)
    _ = 2*M^2/(k^2*D)*(R/2) := by field_simp [hk.ne',hRR.ne',hD.ne']
    _ = _ := by dsimp [R]; ring

/-- The terminal lower load from the contact certificate prevents the acute
terminal blow-up from vanishing. -/
theorem acute_terminal_nonzero {S : Muskat.OneFluid} {x mL mR : ℝ} (C : CornerChart (S.f 0) x)
    (hC : IsPressureCoordinate S x C.F) (E : ContactEstimate S x C.F) (hs : InitialSides (S.f 0) x mL mR)
    (hT : 0 < S.releaseTime x) (hacute : opening mL mR < π/2) {Q : ℂ → ℝ}
    (ht : TendstoLocallyUniformly (fun r => rescaleField (witness S (S.releaseTime x)) (apex (S.f 0) x) r) Q (𝓝[>] 0)) : Q ≠ 0 := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨B,hB,Y,hY,hbound⟩ := acute_scale_bound C hL.continuous hs hacute
  obtain ⟨_,_,Y',hY',hfin⟩ := uniform_contact_product C hC hs hT (witness_zero_at_release S x)
  let T := S.releaseTime x
  let c := apex (S.f 0) x
  let ε := E.threshold/(2*B)
  have hε : 0 < ε := div_pos E.threshold_pos (by positivity)
  intro zero
  rw [zero] at ht
  have small := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp ht _ (isCompact_closedBall (0:ℂ) 1)) ε hε
  have cr : Continuous C.rayRadius := by unfold CornerChart.rayRadius; fun_prop
  have hR : Tendsto C.rayRadius (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have h0 : C.rayRadius 0 = 0 := by simp [CornerChart.rayRadius]
      simpa only [h0] using ((cr.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0))
    · filter_upwards [self_mem_nhdsWithin] with y hy using C.rayRadius_positive hy
  have get : ∀ᶠ y : ℝ in 𝓝[>] 0, (0 < y ∧ y < Y ∧ y < Y' ∧ y < E.scale) ∧
      ∀ z ∈ closedBall (0:ℂ) 1, |rescaleField (witness S T) c (C.rayRadius y) z| < ε := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY'),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds E.scale_pos),hR small] with y hy h1 h2 h3 hh
    exact ⟨⟨hy,h1,h2,h3⟩,fun z hz => by simpa [Real.dist_eq] using hh z hz⟩
  obtain ⟨y,⟨hy,h1,h2,h3⟩,hsm⟩ := get.exists
  let I := (scaleIntegral C.F c (2*y)).toReal
  let R := C.rayRadius y
  let X := pressureRay C.F y
  have hR' : 0 < R := C.rayRadius_positive hy
  have hrX : ‖X-c‖ = R := by simp [X,c,R,CornerChart.rayRadius,pressureRay,C.tip]
  let z := R⁻¹ • (X-c)
  have hz : z ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR'),hrX,inv_mul_cancel₀ hR'.ne']
  have hX : scalePoint c R z = X := by simp only [scalePoint,z,smul_inv_smul₀ hR'.ne',add_sub_cancel]
  have hpot := hsm z hz
  change |witness S T (scalePoint c R z) / R^2| < ε at hpot
  rw [hX,witness_eq_potential S hT.le] at hpot
  have hlow := E.terminal_lower hT ⟨hy,h3.le⟩ (hfin y ⟨hy,h2.le⟩).1
  change E.threshold ≤ potential S.p T X/y * I at hlow
  rw [div_mul_eq_mul_div,le_div_iff₀ hy] at hlow
  have hI : 0 ≤ I := ENNReal.toReal_nonneg
  have HH := hbound y ⟨hy,h1.le⟩ (hfin y ⟨hy,h2.le⟩).1
  change I*R^2 ≤ B*y at HH
  have hu := (div_lt_iff₀ (sq_pos_of_pos hR')).mp (abs_lt.mp hpot).2
  have hθ : ε*(2*B) = E.threshold := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hlow,mul_le_mul_of_nonneg_right hu.le hI,mul_le_mul_of_nonneg_left HH hε.le,
    congrArg (·*y) hθ,mul_pos E.threshold_pos hy]

end Muskat.Proof
