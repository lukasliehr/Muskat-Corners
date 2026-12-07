module

public import Muskat.One.ChartRadial

@[expose] public section

/-! Scale comparisons for the physical position of the pressure ray. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem integrated_power_lower {h k : ℝ → ℝ} {a s y : ℝ} (hy : 0 < y)
    (hs : 0 < s+1) (hc : Continuous h) (hd : ∀ t ∈ Ioo 0 y, HasDerivAt h (k t) t)
    (hb : ∀ t ∈ Ioo 0 y, a*(t/y)^s ≤ k t) :
    a*y/(s+1) ≤ h y-h 0 := by
  let P (t : ℝ) := a*y/(s+1)*(t/y)^(s+1)
  have hP : Continuous P := continuous_const.mul (Real.continuous_rpow_const hs.le |>.comp
    (continuous_id.div_const y))
  have dP (t : ℝ) (ht : 0 < t) : HasDerivAt P (a*(t/y)^s) t := by
    have H := (((Real.hasDerivAt_rpow_const (p := s+1) (Or.inl (div_pos ht hy).ne')).comp t
      ((hasDerivAt_id t).div_const y)).const_mul (a*y/(s+1)))
    apply H.congr_deriv
    rw [add_sub_cancel_right]
    field_simp
  have H := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) (hc.sub hP).continuousOn
    (fun t ht => ((hd t (by rwa [interior_Icc] at ht)).sub
      (dP t ((interior_Icc (a := 0) (b := y) ▸ ht).1))).hasDerivWithinAt) (fun t ht =>
      sub_nonneg.mpr (hb t (by rwa [interior_Icc] at ht)))
  have hh := H (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy.le
  simp [P, hy.ne', Real.zero_rpow hs.ne'] at hh
  linarith

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def rayDepth (y : ℝ) := (C.F 0).im - (C.F (-(y : ℂ)*Complex.I)).im

def rayRadius (y : ℝ) := ‖C.F (-(y : ℂ)*Complex.I) - C.F 0‖

theorem ray_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt (fun t : ℝ => C.F (-(t : ℂ)*Complex.I))
    (-Complex.I*deriv C.F (-(y : ℂ)*Complex.I)) y := by
  have hz : (-(y : ℂ)*Complex.I).im < 0 := by simpa
  have hline : HasDerivAt (fun t : ℝ => -(t : ℂ)*Complex.I) (-Complex.I) y := by
    simpa using (Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := y)).neg.mul_const Complex.I
  exact ((C.analytic _ hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt (f := fun t : ℝ => -(t : ℂ)*Complex.I) y hline

theorem rayDepth_deriv {y : ℝ} (hy : 0 < y) : HasDerivAt C.rayDepth (deriv C.F (-(y : ℂ)*Complex.I)).re y := by
  unfold rayDepth
  simpa only [Function.comp_def, Complex.imCLM_apply, neg_mul,
    Complex.neg_im, Complex.I_mul_im, neg_neg] using
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (C.ray_deriv hy)).const_sub (C.F 0).im

theorem rayDepth_continuous : Continuous C.rayDepth := by unfold rayDepth; fun_prop

theorem rayRadius_bounds {y : ℝ} (hy : 0 < y) :
    C.rayDepth y ≤ C.rayRadius y ∧ C.rayRadius y ≤ (1+C.slopeBound)*C.rayDepth y := by
  let X (s : ℝ) := (C.F (-(s : ℂ)*Complex.I)).re
  have dX (s : ℝ) (hs : 0 < s) : HasDerivAt X (deriv C.F (-(s : ℂ)*Complex.I)).im s := by
    simpa only [X, Function.comp_def, Complex.reCLM_apply, neg_mul,
      Complex.neg_re, Complex.I_mul_re, neg_neg] using
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (C.ray_deriv hs)
  have hX : Continuous X := by unfold X; fun_prop
  have H₀ : C.rayDepth 0 = 0 := by simp [rayDepth]
  have ha := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
    (((continuous_const (y := (C.slopeBound : ℝ))).mul C.rayDepth_continuous).add hX).continuousOn
    (fun t ht => (((C.rayDepth_deriv ((interior_Icc (a := (0 : ℝ)) (b := y) ▸ ht).1)).const_mul (C.slopeBound : ℝ)).add
      (dX t ((interior_Icc (a := (0 : ℝ)) (b := y) ▸ ht).1))).hasDerivWithinAt) (by
        intro t ht; rw [interior_Icc] at ht
        linarith [(abs_le.mp (C.deriv_slope (-(t : ℂ)*Complex.I) (by simpa using ht.1))).1])
  have hb := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y)
    (((continuous_const (y := (C.slopeBound : ℝ))).mul C.rayDepth_continuous).sub hX).continuousOn
    (fun t ht => (((C.rayDepth_deriv ((interior_Icc (a := (0 : ℝ)) (b := y) ▸ ht).1)).const_mul (C.slopeBound : ℝ)).sub
      (dX t ((interior_Icc (a := (0 : ℝ)) (b := y) ▸ ht).1))).hasDerivWithinAt) (by
        intro t ht; rw [interior_Icc] at ht
        linarith [(abs_le.mp (C.deriv_slope (-(t : ℂ)*Complex.I) (by simpa using ht.1))).2])
  have H₁ := ha (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy.le
  have H₂ := hb (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy.le
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, H₀, mul_zero, zero_add, zero_sub] at H₁ H₂
  have hdiff : |X y-X 0| ≤ C.slopeBound*C.rayDepth y :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hdepth : 0 ≤ C.rayDepth y := by
    have h := integrated_power_lower (a := 0) (s := 0) hy (by norm_num) C.rayDepth_continuous
      (fun t ht => C.rayDepth_deriv ht.1) (fun t ht => by simpa using
        (C.deriv_re (-(t : ℂ)*Complex.I) (by simpa using ht.1)).le)
    simpa [H₀] using h
  have hY : |(C.F (-(y : ℂ)*Complex.I)-C.F 0).im| = C.rayDepth y := by
    rw [Complex.sub_im,abs_sub_comm]
    exact abs_of_nonneg hdepth
  constructor
  · rw [← hY]; exact Complex.abs_im_le_norm _
  · apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [Complex.sub_re,hY]
    simp only [X,Complex.ofReal_zero,neg_zero,zero_mul] at hdiff
    linarith

/-- The distance to the initial tip is comparable to height times chart stretch,
uniformly at all sufficiently small pressure levels. -/
theorem rayRadius_comparable {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ k > 0, ∃ K > 0, ∃ r > 0, ∀ y : ℝ, 0 < y → y ≤ r →
      k*(y*‖deriv C.F (-(y : ℂ)*Complex.I)‖) ≤ C.rayRadius y ∧
      C.rayRadius y ≤ K*(y*‖deriv C.F (-(y : ℂ)*Complex.I)‖) := by
  let b := (arctan mR-arctan mL)/π
  have hb : -1 < b := (lt_div_iff₀ Real.pi_pos).mpr (by linarith [neg_pi_div_two_lt_arctan mR,arctan_lt_pi_div_two mL])
  let ε := (b+1)/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨r, hr, hpow⟩ := C.derivative_ray_powers hg hs hε
  let p := b+ε
  let q := b-ε
  let A := 1 + (C.slopeBound : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hp : 0 < p+1 := by dsimp [p]; linarith
  have hq : 0 < q+1 := by dsimp [q,ε]; linarith
  refine ⟨1/(A*(p+1)),by positivity,A/(q+1),by positivity,r,hr,?_⟩
  intro y hy hyr
  let d (s : ℝ) := deriv C.F (-(s : ℂ)*Complex.I)
  have hdn (s : ℝ) (hsp : 0 < s) : 0 < ‖d s‖ := norm_pos_iff.mpr (fun he =>
    (C.deriv_re (-(s : ℂ)*Complex.I) (by simpa)).ne' (congrArg Complex.re he))
  have hdc : ∀ t ∈ Ioo 0 y, HasDerivAt C.rayDepth (d t).re t :=
    fun t ht => C.rayDepth_deriv ht.1
  have h₀ : C.rayDepth 0 = 0 := by simp [rayDepth]
  have hP := integrated_power_lower (a := ‖d y‖/A) hy hp C.rayDepth_continuous hdc (by
    intro t ht
    have H := (le_div_iff₀ (hdn y hy)).mp (hpow t y ht.1 ht.2.le hyr).1
    have hslope := C.deriv_slope (-(t : ℂ)*Complex.I) (by simpa using ht.1)
    have hpos := C.deriv_re (-(t : ℂ)*Complex.I) (by simpa using ht.1)
    have hnorm := Complex.norm_le_abs_re_add_abs_im (d t)
    change |(d t).im| ≤ _ at hslope
    change 0 < (d t).re at hpos
    rw [abs_of_pos hpos] at hnorm
    rw [div_mul_eq_mul_div, div_le_iff₀ hA]
    dsimp only [A,p,b,d] at H hslope ⊢
    linarith)
  have hQ := integrated_power_lower (a := -‖d y‖) (h := -C.rayDepth) (k := fun t => -(d t).re)
    hy hq C.rayDepth_continuous.neg (fun t ht => (hdc t ht).neg) (by
      intro t ht
      have H := (div_le_iff₀ (hdn y hy)).mp (hpow t y ht.1 ht.2.le hyr).2
      have h := (le_abs_self (d t).re).trans (Complex.abs_re_le_norm (d t))
      change -‖d y‖*(t/y)^q ≤ -(d t).re
      dsimp only [q,b,d] at H h ⊢
      linarith)
  simp only [Pi.neg_apply,h₀,neg_zero,sub_zero] at hP hQ
  obtain ⟨h₁,h₂⟩ := C.rayRadius_bounds hy
  constructor
  · apply le_trans _ (hP.trans h₁)
    change 1/(A*(p+1))*(y*‖d y‖) ≤ (‖d y‖/A)*y/(p+1)
    apply le_of_eq; field_simp
  · apply h₂.trans
    have Hy : C.rayDepth y ≤ ‖d y‖*y/(q+1) := by linarith [show -‖d y‖*y/(q+1) = -(‖d y‖*y/(q+1)) by ring]
    calc
      _ ≤ A*(‖d y‖*y/(q+1)) := mul_le_mul_of_nonneg_left Hy hA.le
      _ = _ := by change _ = A/(q+1)*(y*‖d y‖); ring

/-- Relative power bounds for the actual physical ray distance. -/
theorem rayRadius_powers {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    {ε : ℝ} (hε : 0 < ε) :
    let α := 1 + (arctan mR-arctan mL)/π
    ∃ k > 0, ∃ K > 0, ∃ r > 0, ∀ v y : ℝ, 0 < v → v ≤ y → y ≤ r →
      k*(v/y)^(α+ε) ≤ C.rayRadius v/C.rayRadius y ∧
      C.rayRadius v/C.rayRadius y ≤ K*(v/y)^(α-ε) := by
  intro α
  obtain ⟨k,hk,K,hK,r₁,hr₁,hrc⟩ := C.rayRadius_comparable hg hs
  obtain ⟨r₂,hr₂,hp⟩ := C.derivative_ray_powers hg hs hε
  refine ⟨k/K, div_pos hk hK,K/k,div_pos hK hk,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro v y hv hvy hyr
  have hy := hv.trans_le hvy
  let d (s : ℝ) := ‖deriv C.F (-(s : ℂ)*Complex.I)‖
  have hd : 0 < d y := norm_pos_iff.mpr (fun he =>
    (C.deriv_re (-(y : ℂ)*Complex.I) (by simpa)).ne' (congrArg Complex.re he))
  have Hr := hrc y hy (hyr.trans (min_le_left _ _))
  have Hv := hrc v hv (hvy.trans (hyr.trans (min_le_left _ _)))
  have hypos := (mul_pos hk (mul_pos hy hd)).trans_le Hr.1
  let b := (arctan mR-arctan mL)/π
  have H := hp v y hv hvy (hyr.trans (min_le_right _ _))
  have h1 : (v/y)^(b+ε)*d y ≤ d v := (le_div_iff₀ hd).mp H.1
  have h2 : d v ≤ (v/y)^(b-ε)*d y := (div_le_iff₀ hd).mp H.2
  have e1 : α+ε = (b+ε)+1 := by dsimp [α,b]; ring
  have e2 : α-ε = (b-ε)+1 := by dsimp [α,b]; ring
  rw [e1,e2,Real.rpow_add_one (div_pos hv hy).ne',Real.rpow_add_one (div_pos hv hy).ne',
    le_div_iff₀ hypos, div_le_iff₀ hypos]
  constructor
  · calc
      _ ≤ k/K*((v/y)^(b+ε)*(v/y))*(K*(y*d y)) := by gcongr; exact Hr.2
      _ = k*(v*((v/y)^(b+ε)*d y)) := by field_simp
      _ ≤ k*(v*d v) := by gcongr
      _ ≤ _ := Hv.1
  · calc
      _ ≤ K*(v*d v) := Hv.2
      _ ≤ K*(v*((v/y)^(b-ε)*d y)) := by gcongr
      _ = K/k*((v/y)^(b-ε)*(v/y))*(k*(y*d y)) := by field_simp
      _ ≤ _ := by gcongr; exact Hr.1

end CornerChart
end Muskat.Proof
