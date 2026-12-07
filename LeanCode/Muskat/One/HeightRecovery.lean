module

public import Muskat.One.RecoveryGeometry
public import Muskat.One.PinQuadraticBarrier
public import Muskat.One.TraceRecovery

@[expose] public section

/-! # Uniform improvement of the pinned height from the actual trace moment -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff Laplacian

namespace Muskat.Proof

/-- The selected exterior coefficient of the scaled initial graph completed at
`2ρ`. The time parameter in the pressure chart is the ray scale `y`. -/
def recoverySource {S : Muskat.OneFluid} {x : ℝ} (C : CornerChart (S.f 0) x) (y ρ : ℝ) : RealField :=
  let g := rescaleGraph (S.f 0) (apex (S.f 0) x) (C.rayRadius y)
  have cg : Continuous g := (((S.lipschitz.choose_spec.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).div_const _)
  capSource (capCompletion (below g) (2*ρ)) (capCompletion_open (isOpen_below cg) _).measurableSet

/-- Uniform height recovery for all pins of all sufficiently small chart scales.
`K` is any common bound on the normalized radial ratios. The two thresholds are
fixed before the scale, the pin, the load, and the obstacle solution. -/
theorem pinned_height_improvement {S : Muskat.OneFluid} {x mL mR : ℝ} (C : CornerChart (S.f 0) x)
    (hC : IsPressureCoordinate S x C.F) (hs : InitialSides (S.f 0) x mL mR)
    {ρ a Y₀ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/16) (ha : 0 < a) (ha1 : 4*a ≤ 1) (hY₀ : 0 < Y₀)
    (himages : ∀ y ∈ Ioc 0 Y₀, ∀ z : ℂ, z.im ≤ 0 → ‖z‖ ≤ 4*a → ‖C.scaledMap y z‖ < ρ/4) :
    ∃ Y > 0, ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 → ∃ lam > 0, ∃ σ > 0, ∀ {y e s K : ℝ}, y ∈ Ioc 0 Y →
      0 < e → e < ρ/4 → 0 ≤ s → 1 ≤ K → (∀ v ∈ Ioc (0:ℝ) 1, v ≤ K*(C.scaledRadius y v)^2) →
      ∀ V : DiskObstacle e s (recoverySource C y ρ),
        traceMoment (pinTrace a ha (fun u : ℝ => C.scaledMap y u) V.value) ≤ lam/K →
        s ≤ σ/K → pinHeight e ρ V.value ≤ δ → pinHeight e ρ V.value ≤ δ/2 := by
  obtain ⟨k,hk,M,hM,Y₁,hY₁,near⟩ := C.scaled_near_ratio hC hs
  obtain ⟨D,hD,Y₂,hY₂,arc⟩ := C.scaled_boundary_increment hC hs
  obtain ⟨η,hη,Y₃,hY₃,far⟩ := C.scaled_outer_clearance hC hs (a := a/4) (by positivity) (by linarith)
  let Y := min Y₀ (min Y₁ (min Y₂ Y₃))
  refine ⟨Y,lt_min hY₀ (lt_min hY₁ (lt_min hY₂ hY₃)),?_⟩
  intro δ hδ hδ1
  let q := min (1/8) (δ/(8*(M^2+1)))
  have hq : 0 < q := lt_min (by norm_num) (by positivity)
  have qsmall := (le_div_iff₀ (by positivity : 0 < 8*(M^2+1))).mp (min_le_right (1/8:ℝ) (δ/(8*(M^2+1))))
  change q*(8*(M^2+1)) ≤ δ at qsmall
  have qδ : q ≤ δ/2 := by nlinarith [mul_nonneg hq.le (sq_nonneg M)]
  have qM : q*M^2 ≤ δ/8 := by linarith
  obtain ⟨c,hc,high⟩ := large_boundary_value_uniform hq hD
  let lam := min (c*k^2/2) (δ*k^2*π/32)
  let σ := min (q*ρ^2) (min (q*η^2) (δ*k^2*a/16))
  have hlam : 0 < lam := lt_min (by positivity) (by positivity)
  have hσ : 0 < σ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨lam,hlam,σ,hσ,?_⟩
  intro y e s K hy he heρ hS hK budget V hJ hs' hboot
  let G := C.scaledMap y
  let g := rescaleGraph (S.f 0) (apex (S.f 0) x) (C.rayRadius y)
  let f := pinTrace a ha (fun u : ℝ => G u) V.value
  let J := traceMoment f
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have cg : Continuous g := (((S.lipschitz.choose_spec.continuous.comp
    (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).div_const _)
  have hG := C.scaledMap_continuous y
  have hbi := CornerChart.scaledMap_bijOn hC hy.1
  have G₀ : G 0 = 0 := C.scaledMap_zero _
  have sσ : s ≤ σ := hs'.trans (div_le_self hσ.le hK)
  have sρ : s ≤ q*ρ^2 := sσ.trans (min_le_left ..)
  have sη : s ≤ q*η^2 := sσ.trans ((min_le_right ..).trans (min_le_left ..))
  have hsize := himages y ⟨hy.1,hy.2.trans (min_le_left ..)⟩
  have hnear {z : ℂ} (hz : z.im ≤ 0) (hp : 0 < ‖z‖) (hzt : ‖z‖ ≤ 1/2) := near hy.1 (hy.2.trans ((min_le_right ..).trans (min_le_left ..))) hz hp hzt
  have hY₂' : y ≤ Y₂ := hy.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..)))
  have hfar := far hy.1 (hy.2.trans ((min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))))
  have hi := pinTrace_integrable he (by linarith) ha V (hG.comp Complex.continuous_ofReal) G₀
  have fB (u : ℝ) : f u ∈ Icc 0 s := ⟨mul_nonneg (traceCutoff a ha).nonneg (V.bounds _).1,
    (mul_le_of_le_one_left (V.bounds _).1 (traceCutoff a ha).le_one).trans (V.bounds _).2⟩
  have Jn : 0 ≤ J := integral_nonneg (fun u => div_nonneg (fB u).1 (sq_nonneg _))
  have param (z : ℂ) (hz : z.im ≤ 0) (hp : 0 < ‖z‖) (hzt : ‖z‖ ≤ 1/2) : k^2*‖z‖ ≤ K*‖G z‖^2 := by
    have H := (hnear hz hp hzt).1
    have hn : 0 ≤ C.scaledRadius y ‖z‖ := div_nonneg (norm_nonneg _) (C.rayRadius_positive hy.1).le
    have hsq := (sq_le_sq₀ (mul_nonneg hk.le hn) (norm_nonneg _)).mpr H
    have hb := budget ‖z‖ ⟨hp,by linarith⟩
    nlinarith only [mul_le_mul_of_nonneg_left hsq hK0.le,mul_le_mul_of_nonneg_left hb (sq_nonneg k)]
  have Vboot (z : ℂ) (hz : e < ‖z‖) (hz' : ‖z‖ < ρ) : V.value z ≤ (Real.sqrt δ)^2*‖z‖^2 := by
    rw [Real.sq_sqrt hδ.le]
    exact (value_le_pinHeight he V.bounds hz hz').trans (mul_le_mul_of_nonneg_right hboot (sq_nonneg _))
  have hbsource : ∀ᵐ z ∂(volume : Measure ℂ), recoverySource C y ρ z ≤ 1 :=
    (capSource_range (capCompletion (below g) (2*ρ)) (capCompletion_open (isOpen_below cg) _).measurableSet).mono (fun z hz => hz.2)
  have low (u : ℝ) (hu : |u| < a) : V.value (G u) ≤ q*‖G u‖^2 := by
    by_cases h : u = 0
    · subst u
      rw [Complex.ofReal_zero,G₀,V.boundary 0 (fun h => by have h' : e < ‖(0:ℂ)‖ := h.1; simp at h'; linarith),capLift_inner s (by simp)]
      positivity
    by_contra! hhi
    have hnorm := norm_pos_iff.mpr (C.scaledMap_ne_zero hy.1 (by exact_mod_cast h : (u:ℂ) ≠ 0))
    have hb := high he hρ (by linarith) heρ (Real.sqrt_pos.mpr hδ) (Real.sqrt_le_one.mpr hδ1) V hbsource Vboot (G := fun u : ℝ => G u) (f := f) hi
      (fun z => (fB z).1) (abs_pos.mpr h) hnorm (hsize (u:ℂ) (by simp) (by rw [Complex.norm_real,Real.norm_eq_abs]; linarith)) (fun v hv => by
        have hdist : |v-u| ≤ |u|/2 := by rw [abs_of_nonneg (sub_nonneg.mpr hv.1)]; linarith [hv.2]
        have hv' : |v| ≤ 2*a := by linarith [abs_sub_abs_le_abs_sub v u]
        exact ⟨by simp [f,pinTrace,traceCutoff_one ha hv'],arc hy.1 hY₂' (abs_pos.mpr h) (by linarith) hv⟩) hhi.le
    change c*‖G u‖^2/|u| ≤ J at hb
    have h1 := (div_le_iff₀ (abs_pos.mpr h)).mp hb
    have h2 := (le_div_iff₀ hK0).mp hJ
    change J*K ≤ lam at h2
    have hparam := param (u:ℂ) (by simp) (by simpa using abs_pos.mpr h) (by simp; linarith)
    rw [Complex.norm_real,Real.norm_eq_abs] at hparam
    have h3 := min_le_left (c*k^2/2) (δ*k^2*π/32)
    change lam ≤ c*k^2/2 at h3
    have hp := mul_pos (mul_pos hc (sq_pos_of_pos hk)) (abs_pos.mpr h)
    nlinarith only [mul_le_mul_of_nonneg_left hparam hc.le,mul_le_mul_of_nonneg_left h1 hK0.le,
      mul_le_mul_of_nonneg_right h2 (abs_nonneg u),mul_le_mul_of_nonneg_right h3 (abs_nonneg u),hp]
  have hg (z : ℂ) (hz : z.im = g z.re) : V.value z ≤ q*‖z‖^2 := by
    obtain ⟨u,hu⟩ := CornerChart.scaledMap_boundary hC hy.1 hz
    change G u = z at hu
    rw [← hu]
    rcases lt_or_ge |u| a with h | h
    · exact low u h
    · have hη' := hfar (u:ℂ) (by simp) (by simpa using (show a/4 ≤ |u| by linarith))
      exact (V.bounds _).2.trans (sη.trans (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hη.le (norm_nonneg _)).mpr hη') hq.le))
  have ext (z : ℂ) (hz : z ∉ below g) (hze : e < ‖z‖) (hzr : ‖z‖ < ρ) : V.value z ≤ q*‖z‖^2 :=
    pin_exterior_quadratic cg hρ (by linarith) he (by linarith) hq.le (by linarith [min_le_left (1/8:ℝ) (δ/(8*(M^2+1)))])
      V sρ (fun z hz _ _ => hg z hz) z hz hze hzr
  apply pinHeight_le_of_bound he (by positivity)
  intro z hze hzr
  by_cases hz : z ∈ below g
  · obtain ⟨w,hw,hg⟩ := hbi.surjOn hz
    change G w = z at hg
    rw [← hg]
    rcases lt_or_ge ‖w‖ (a/4) with hw' | hw'
    · have hw0 : 0 < ‖w‖ := norm_pos_iff.mpr (fun hh => by change w.im < 0 at hw; simp [hh] at hw)
      have hwI : w.im < 0 := hw
      have hyim := neg_pos.mpr hwI
      have hp := pin_halfDisk_majorant (isOpen_below cg) hρ (by linarith) he (by linarith) ha hG (C.scaledMap_analytic hy.1) hbi.mapsTo hsize V hwI hw'
      have hf : Continuous f := (traceCutoff a ha).continuous.mul (V.continuous.comp (hG.comp Complex.continuous_ofReal))
      have hpo := poisson_recovery hf (fun u => (fB u).1) (fun u => (fB u).2) hi hyim w.abs_re_le_norm hw0
        (M := q*M^2*‖G w‖^2) (by positivity) (fun u hu => by
          have hu' : |u| < a := by linarith
          have hratio := (hnear hwI.le hw0 (by linarith)).2 u hu
          have hcut : f u ≤ V.value (G u) := mul_le_of_le_one_left (V.bounds _).1 (traceCutoff a ha).le_one
          exact hcut.trans ((low u hu').trans (by nlinarith only [mul_le_mul_of_nonneg_left ((sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM.le (norm_nonneg _))).mpr hratio) hq.le])))
      change halfPoisson f ⟨w.re,- -w.im⟩ ≤ _ at hpo
      rw [neg_neg,Complex.eta] at hpo
      change V.value (G w) ≤ halfPoisson f w + (2*s/a)*(-w.im) at hp
      have hp₁ := param w hwI.le hw0 (by linarith)
      have hY : (-w.im)*k^2 ≤ K*‖G w‖^2 := by nlinarith [mul_le_mul_of_nonneg_right ((show -w.im ≤ |w.im| by simpa using le_abs_self (-w.im)).trans w.abs_im_le_norm) (sq_nonneg k)]
      have term {b c : ℝ} (hb : 0 ≤ b) (hbc : b ≤ c/K) : (-w.im)*b ≤ c/k^2*‖G w‖^2 := by
        rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hk)]
        nlinarith only [mul_le_mul_of_nonneg_left hY hb,mul_le_mul_of_nonneg_right ((le_div_iff₀ hK0).mp hbc) (sq_nonneg ‖G w‖)]
      have hlam' : 4/π*(lam/k^2) ≤ δ/8 := by
        have hh := min_le_right (c*k^2/2) (δ*k^2*π/32)
        change lam ≤ _ at hh
        field_simp [pi_pos,hk.ne']; linarith
      have hσ' : 2/a*(σ/k^2) ≤ δ/8 := by
        have hh := (min_le_right (q*ρ^2) (min (q*η^2) (δ*k^2*a/16))).trans (min_le_right ..)
        change σ ≤ _ at hh
        field_simp [ha,hk.ne']; linarith
      have u₁ := mul_le_mul_of_nonneg_left (term Jn hJ) (by positivity : 0 ≤ 4/π)
      have u₂ := mul_le_mul_of_nonneg_left (term hS hs') (by positivity : 0 ≤ 2/a)
      change halfPoisson f w ≤ q*M^2*‖G w‖^2 + _*J at hpo
      have ca := mul_le_mul_of_nonneg_right qM (sq_nonneg ‖G w‖)
      have cb := mul_le_mul_of_nonneg_right hlam' (sq_nonneg ‖G w‖)
      have cc := mul_le_mul_of_nonneg_right hσ' (sq_nonneg ‖G w‖)
      simp only [div_eq_mul_inv] at hp hpo u₁ u₂ ca cb cc ⊢
      linarith only [hp,hpo,u₁,u₂,ca,cb,cc,mul_nonneg hδ.le (sq_nonneg ‖G w‖)]
    · exact (V.bounds _).2.trans (sη.trans ((mul_le_mul_of_nonneg_left ((sq_le_sq₀ hη.le (norm_nonneg _)).mpr (hfar w hw.le hw')) hq.le).trans (mul_le_mul_of_nonneg_right qδ (sq_nonneg _))))
  · exact (ext z hz hze hzr).trans (mul_le_mul_of_nonneg_right qδ (sq_nonneg _))

end Muskat.Proof
