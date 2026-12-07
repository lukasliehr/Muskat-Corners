module

public import Muskat.One.SampleComparison

@[expose] public section

/-! Equivalence of the vertical pressure accumulation and the inverse-square ray integral. -/

noncomputable section
open Set Filter MeasureTheory Metric Function InnerProductSpace
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

/-- The nonnegative physical inverse-square distance integral in the pressure parameter. -/
def scaleIntegral (F : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℝ≥0∞ :=
  ∫⁻ y in Ioo 0 r, ENNReal.ofReal ((‖pressureRay F y - c‖^2)⁻¹)

theorem finite_at_zero_iff_any_radius {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫⁻ x in Ioo 0 a, ENNReal.ofReal (f x)) < ⊤ ↔ (∫⁻ x in Ioo 0 b, ENNReal.ofReal (f x)) < ⊤ := by
  suffices H : ∀ {a b : ℝ}, 0 < a → (∫⁻ x in Ioo 0 a, ENNReal.ofReal (f x)) < ⊤ →
      (∫⁻ x in Ioo 0 b, ENNReal.ofReal (f x)) < ⊤ from ⟨H ha,H hb⟩
  intro a b ha hi
  have hsub : Ioo 0 b ⊆ Ioo 0 a ∪ Icc a b :=
    fun x hx => (lt_or_ge x a).elim (fun h => Or.inl ⟨hx.1,h⟩) (fun h => Or.inr ⟨h,hx.2.le⟩)
  have hc : ContinuousOn f (Icc a b) := hf.mono (fun _ hx => ha.trans_le hx.1)
  have hint := hc.integrableOn_compact (μ := volume) isCompact_Icc
  have ha' := (lintegral_ofReal_le_lintegral_enorm _).trans_lt hint.2
  exact ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans_lt
    (ENNReal.add_lt_top.mpr ⟨hi,ha'⟩)

theorem compare_scaled_density {k K a A L r d y D v p : ℝ}
    (hk : 0 < k) (hK : 0 < K) (ha : 0 < a) (hA : 0 < A) (hL : 0 < L)
    (hr : 0 < r) (hd : 0 < d) (hy : 0 < y) (hD : 0 < D) (hv : 0 < v)
    (hr₁ : k*(y*D) ≤ r) (hr₂ : r ≤ K*(y*D)) (hd₁ : d ≤ r) (hd₂ : r ≤ L*d)
    (hv₁ : v ≤ D) (hv₂ : D ≤ L*v) (hp₁ : a*y ≤ p) (hp₂ : p ≤ A*y) :
    a/(L*K)*(r^2)⁻¹ ≤ v*(p/d^3) ∧ v*(p/d^3) ≤ (A*L^3/k)*(r^2)⁻¹ := by
  have h1 : r/(K*y*L) ≤ v := by rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hv₂ (mul_nonneg hK.le hy.le)]
  have h2 : v ≤ r/(k*y) := by rw [le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hv₁ (mul_nonneg hk.le hy.le)]
  have h3 : r/L ≤ d := (div_le_iff₀ hL).mpr (by linarith)
  have hp : 0 ≤ p := (mul_pos ha hy).le.trans hp₁
  constructor
  · calc
      _ = (r/(K*y*L)) * (a*y/r^3) := by field_simp
      _ ≤ _ := mul_le_mul h1 (div_le_div₀ hp hp₁ (pow_pos hd _) (pow_le_pow_left₀ hd.le hd₁ 3))
        (by positivity) hv.le
  · calc
      _ ≤ (r/(k*y))*(A*y/(r/L)^3) := mul_le_mul h2
        (div_le_div₀ (mul_nonneg hA.le hy.le) hp₂ (by positivity) (pow_le_pow_left₀ (by positivity) h3 3))
        (by positivity) (by positivity)
      _ = _ := by field_simp

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- Changing variables by the vertical depth of the ray compares the densities
of the two release detectors. -/
theorem accumulation_iff_scaleIntegral {p : ℂ → ℝ} (hp : IsPressure p (below g))
    (hP : ∀ w : ℂ, w.im < 0 → p (C.F w) = -w.im) {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hb : ∀ x, |g x| ≤ H) {mL mR : ℝ} (hs : InitialSides g x₀ mL mR)
    {R s : ℝ} (hR : 0 < R) (hs' : 0 < s) :
    accumulation p (apex g x₀) R < ⊤ ↔ scaleIntegral C.F (apex g x₀) s < ⊤ := by
  obtain ⟨a,ha,A,hA,r₁,hr₁,hval⟩ := C.vertical_ray_pressure hg hb hs hp hP
  obtain ⟨k,hk,K,hK,r₂,hr₂,hsz⟩ := C.rayRadius_comparable hg.continuous hs
  let r := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let d := C.rayDepth
  let v (y : ℝ) := (deriv C.F (-(y : ℂ)*Complex.I)).re
  let u (t : ℝ) := p (sample (apex g x₀) t)/t^3
  let f (y : ℝ) := (C.rayRadius y^2)⁻¹
  let L' := 1+(C.slopeBound : ℝ)
  have hL : 0 < L' := by dsimp [L']; positivity
  have hd0 : d 0 = 0 := by simp [d,rayDepth]
  have hdp (y : ℝ) (hy : 0 < y) : 0 < v y := C.deriv_re _ (by simpa)
  have hmono : StrictMonoOn d (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _) C.rayDepth_continuous.continuousOn
    intro y hy
    rw [interior_Ici] at hy
    exact (C.rayDepth_deriv hy).deriv ▸ hdp y hy
  have hdm (y : ℝ) (hy : 0 < y) : 0 < d y := hd0 ▸ hmono (show (0 : ℝ) ∈ Ici (0 : ℝ) by simp) hy.le hy
  have hbounds (y : ℝ) (hy : y ∈ Ioo 0 r) :
      a/(L'*K)*f y ≤ v y*u (d y) ∧ v y*u (d y) ≤ (A*L'^3/k)*f y := by
    have H₁ := hval y hy.1 (hy.2.le.trans (min_le_left _ _))
    have H₂ := hsz y hy.1 (hy.2.le.trans (min_le_right _ _))
    have Hb := C.rayRadius_bounds hy.1
    let D := deriv C.F (-(y : ℂ)*Complex.I)
    have hpos := hdp y hy.1
    have hDn : D ≠ 0 := fun h => hpos.ne' (congrArg Complex.re h)
    have hsl := C.deriv_slope (-(y : ℂ)*Complex.I) (by simpa using hy.1)
    have hnorm := Complex.norm_le_abs_re_add_abs_im D
    change 0 < D.re at hpos
    rw [abs_of_pos hpos] at hnorm
    have hDF : ‖D‖ ≤ L'*v y := by
      change ‖D‖ ≤ (1+(C.slopeBound : ℝ))*D.re
      change |D.im| ≤ (C.slopeBound : ℝ)*D.re at hsl
      linarith
    have hRpos := (hdm y hy.1).trans_le Hb.1
    exact compare_scaled_density hk hK ha hA hL hRpos (hdm y hy.1) hy.1 (norm_pos_iff.mpr hDn)
      hpos H₂.1 H₂.2 Hb.1 Hb.2 ((le_abs_self _).trans (Complex.abs_re_le_norm D)) hDF H₁.1 H₁.2
  have hchange : (∫⁻ t in Ioo 0 (d r), ENNReal.ofReal (u t)) =
      ∫⁻ y in Ioo 0 r, ENNReal.ofReal (v y*u (d y)) := by
    have hi := C.rayDepth_continuous.continuousOn.image_Ioo_of_strictMonoOn hr.le
      (hmono.mono (fun y hy => hy.1))
    change d '' Ioo 0 r = Ioo (d 0) (d r) at hi
    rw [hd0] at hi
    rw [← hi,lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioo
      (fun y (hy : y ∈ Ioo 0 r) => (C.rayDepth_deriv hy.1).hasDerivWithinAt)
      (hmono.monotoneOn.mono (fun y hy => hy.1.le))]
    exact setLIntegral_congr_fun measurableSet_Ioo (fun y hy => (ENNReal.ofReal_mul (hdp y hy.1).le).symm)
  have hcu : ContinuousOn u (Ioi 0) :=
    ((hp.1.comp (show Continuous (sample (apex g x₀)) by unfold sample; fun_prop)).continuousOn).div
      (continuous_id.pow 3).continuousOn (fun x hx => pow_ne_zero _ (ne_of_gt hx))
  have hcf : ContinuousOn f (Ioi 0) := by
    have hF : Continuous C.rayRadius := by unfold rayRadius; fun_prop
    apply (hF.pow 2).continuousOn.inv₀
    intro x hx
    exact pow_ne_zero _ ((hdm x hx).trans_le (C.rayRadius_bounds hx).1).ne'
  change (∫⁻ t in Ioo 0 R, ENNReal.ofReal (u t)) < ⊤ ↔ _
  rw [finite_at_zero_iff_any_radius hcu hR (hdm r hr),hchange]
  have he : scaleIntegral C.F (apex g x₀) s = ∫⁻ y in Ioo 0 s, ENNReal.ofReal (f y) := by
    simp only [scaleIntegral,f,rayRadius,pressureRay,C.tip]
  rw [he,finite_at_zero_iff_any_radius hcf hs' hr]
  let c := a/(L'*K)
  let c' := A*L'^3/k
  have hc : 0 < c := by dsimp [c]; positivity
  have hlow : ENNReal.ofReal c*(∫⁻ y in Ioo 0 r, ENNReal.ofReal (f y)) ≤
      ∫⁻ y in Ioo 0 r, ENNReal.ofReal (v y*u (d y)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo (fun y hy => (ENNReal.ofReal_mul hc.le).symm.trans_le
      (ENNReal.ofReal_le_ofReal (hbounds y hy).1))
  have hupp : (∫⁻ y in Ioo 0 r, ENNReal.ofReal (v y*u (d y))) ≤
      ENNReal.ofReal c'*(∫⁻ y in Ioo 0 r, ENNReal.ofReal (f y)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact setLIntegral_mono' measurableSet_Ioo (fun y hy => (ENNReal.ofReal_le_ofReal (hbounds y hy).2).trans_eq
      (ENNReal.ofReal_mul (show 0 ≤ c' by dsimp [c']; positivity)))
  exact ⟨fun h => ENNReal.lt_top_of_mul_ne_top_right (hlow.trans_lt h).ne
    (ENNReal.ofReal_pos.mpr hc).ne',fun h => hupp.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h)⟩

end CornerChart
end Muskat.Proof
