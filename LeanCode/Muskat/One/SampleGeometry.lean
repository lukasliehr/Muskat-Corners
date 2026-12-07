module

public import Muskat.One.RadialScale

@[expose] public section

/-! Quantitative interior clearance of pressure-ray samples. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem initial_oneSided_secant_bound {g : ℝ → ℝ} {x₀ mL mR : ℝ}
    (hg : Continuous g) (hs : InitialSides g x₀ mL mR) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > 0, ∀ x : ℝ, |x-x₀| < r →
      |g x-g x₀-(if x < x₀ then mL else mR)*(x-x₀)| ≤ ε*|x-x₀| := by
  obtain ⟨⟨d,hd,hds⟩,hL,hR⟩ := hs
  have H (m : ℝ) {s : Set ℝ} (h : Tendsto (deriv g) (𝓝[s] x₀) (𝓝 m)) :
      ∀ᶠ u in 𝓝 x₀, u ∈ s → |deriv g u - m| < ε :=
    eventually_nhdsWithin_iff.mp (by simpa [Real.dist_eq] using Metric.tendsto_nhds.mp h ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp ((H mL hL).and (H mR hR))
  refine ⟨min d r,lt_min hd hr,?_⟩
  intro x hx
  have hxd := (abs_lt.mp (hx.trans_le (min_le_left _ _)))
  have hxr := (abs_lt.mp (hx.trans_le (min_le_right _ _)))
  rcases lt_trichotomy x x₀ with h | rfl | h
  · rw [if_pos h]
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope g h hg.continuousOn
      ((hds.differentiableOn (by decide)).mono (fun w hw => Or.inl ⟨by linarith [hw.1,hxd.1],hw.2⟩))
    have huB : u ∈ ball x₀ r := mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,hxr.1])
    have hm := (hball huB).1 hu.2
    have H := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
    rw [show g x-g x₀-mL*(x-x₀) = (deriv g u-mL)*(x-x₀) by linarith [H],abs_mul]
    exact mul_le_mul_of_nonneg_right hm.le (abs_nonneg _)
  · simp
  · rw [if_neg h.not_gt]
    obtain ⟨u,hu,he⟩ := exists_deriv_eq_slope g h hg.continuousOn
      ((hds.differentiableOn (by decide)).mono (fun w hw => Or.inr ⟨hw.1,by linarith [hw.2,hxd.2]⟩))
    have huB : u ∈ ball x₀ r := mem_ball.mpr (by rw [Real.dist_eq,abs_lt]; constructor <;> linarith [hu.1,hu.2,hxr.2])
    have hm := (hball huB).2 hu.1
    have H := (eq_div_iff (sub_ne_zero.mpr h.ne')).mp he
    rw [show g x-g x₀-mR*(x-x₀) = (deriv g u-mR)*(x-x₀) by linarith [H],abs_mul]
    exact mul_le_mul_of_nonneg_right hm.le (abs_nonneg _)

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem ray_derivative_angle {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    Tendsto (fun y : ℝ => (deriv C.F (-(y : ℂ)*Complex.I)).arg) (𝓝[>] 0)
      (𝓝 ((arctan mL+arctan mR)/2)) := by
  let b := (arctan mR-arctan mL)/π
  have h0 : Tendsto (fun y : ℝ => -(y : ℂ)*Complex.I) (𝓝[>] 0) (𝓝[{w : ℂ | w.im < 0}] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa [Pi.neg_def,Pi.mul_def] using ((Complex.continuous_ofReal.neg.mul continuous_const).continuousAt
        (x := 0)).continuousWithinAt.tendsto (s := Ioi (0 : ℝ))
    · filter_upwards [self_mem_nhdsWithin] with y hy
      change (-(y : ℂ)*Complex.I).im < 0
      simpa using hy
  have hh := (C.derivative_phase hg hs).comp h0
  have h := hh.add_const (b*(-π/2))
  have hr : arctan mR + b*(-π/2) = (arctan mL+arctan mR)/2 := by dsimp [b]; field_simp; ring
  rw [hr] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  change _ - b*lowerAngle (-(y : ℂ)*Complex.I) + _ = _
  have harg : lowerAngle (-(y : ℂ)*Complex.I) = -π/2 := by
    have he : Complex.I * (-(y : ℂ)*Complex.I) = (y : ℂ) := by linear_combination -(y : ℂ)*Complex.I_sq
    rw [lowerAngle,he,Complex.arg_ofReal_of_nonneg (show 0 ≤ y from le_of_lt hy),zero_sub,neg_div]
  rw [harg,sub_add_cancel]

theorem inward_margin (θ m : ℝ) (h : |θ-arctan m| < π/2) :
    0 < Real.cos θ + m*Real.sin θ := by
  have hp := Real.cos_pos_of_mem_Ioo (abs_lt.mp h)
  rw [Real.cos_sub,Real.sin_arctan,Real.cos_arctan] at hp
  have hq : 0 < Real.sqrt (1+m^2) := by positivity
  apply (div_pos_iff_of_pos_right hq).mp
  apply (show (Real.cos θ + m*Real.sin θ)/√(1+m^2) = Real.cos θ*(1/√(1+m^2))+Real.sin θ*(m/√(1+m^2)) by ring) ▸ hp

theorem ray_clearance {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ k > 0, ∃ r > 0, ∀ y : ℝ, 0 < y → y ≤ r →
      k*C.rayRadius y ≤ g (pressureRay C.F y).re - (pressureRay C.F y).im := by
  let θ := (arctan mL+arctan mR)/2
  let a (m : ℝ) := Real.cos θ + m*Real.sin θ
  have hm (m : ℝ) (h : m = mL ∨ m = mR) : 0 < a m := by
    apply inward_margin
    rcases h with h | h <;> rw [h,abs_lt] <;> dsimp [θ] <;> constructor <;>
      linarith [Real.neg_pi_div_two_lt_arctan mL,Real.arctan_lt_pi_div_two mL,
        Real.neg_pi_div_two_lt_arctan mR,Real.arctan_lt_pi_div_two mR]
  let k := min (a mL) (a mR) / 2
  have hk : 0 < k := half_pos (lt_min (hm mL (Or.inl rfl)) (hm mR (Or.inr rfl)))
  let d (s : ℝ) := deriv C.F (-(s : ℂ)*Complex.I)
  have he (m : ℝ) (h : m=mL ∨ m=mR) :
      ∀ᶠ s in 𝓝[>] (0 : ℝ), k*(d s).re ≤ (d s).re + m*(d s).im := by
    have hlim := C.ray_derivative_angle hg hs
    have H := (Real.continuous_cos.continuousAt.tendsto.comp hlim).add
      ((Real.continuous_sin.continuousAt.tendsto.comp hlim).const_mul m)
    have hkm : k < a m := by
      have hh : min (a mL) (a mR) ≤ a m := h.elim (fun h => h ▸ min_le_left _ _) (fun h => h ▸ min_le_right _ _)
      dsimp only [k]
      linarith [show 0 < min (a mL) (a mR) from lt_min (hm mL (.inl rfl)) (hm mR (.inr rfl))]
    filter_upwards [H (Ioi_mem_nhds hkm), self_mem_nhdsWithin] with s hdir hsp
    have hr := C.deriv_re (-(s : ℂ)*Complex.I) (by simpa using hsp)
    have hn : d s ≠ 0 := fun hd => hr.ne' (congrArg Complex.re hd)
    change k < Real.cos (d s).arg + m*Real.sin (d s).arg at hdir
    rw [Complex.cos_arg hn,Complex.sin_arg,← mul_div_assoc,← add_div,
      lt_div_iff₀ (norm_pos_iff.mpr hn)] at hdir
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (Complex.abs_re_le_norm _)) hk.le).trans hdir.le
  let A := 1+(C.slopeBound : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  let η := k/(2*A)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r,hr,hsec⟩ := initial_oneSided_secant_bound hg hs hη
  have hX : Continuous (fun t : ℝ => (pressureRay C.F t).re) := by unfold pressureRay; fun_prop
  have hX0 : (pressureRay C.F 0).re = x₀ := by simp [pressureRay,C.tip,apex]
  have hXsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), |(pressureRay C.F t).re-x₀| < r := by
    simpa [Real.dist_eq,hX0] using Metric.tendsto_nhds.mp (hX.continuousAt (x := 0)).continuousWithinAt.tendsto r hr
  obtain ⟨R,hR,hprop⟩ := Metric.nhdsWithin_basis_ball.eventually_iff.mp
    (((he mL (.inl rfl)).and (he mR (.inr rfl))).and hXsmall)
  refine ⟨η,hη,R/2,half_pos hR,?_⟩
  intro y hy hyr
  have Hp (s : ℝ) (hs : 0 < s) (hsy : s ≤ y) := hprop (show s ∈ ball 0 R ∩ Ioi 0 from
    ⟨mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hs]; linarith), hs⟩)
  let X (s : ℝ) := (pressureRay C.F s).re
  have Hm (m : ℝ) (hm : m=mL ∨ m=mR) :
      k*C.rayDepth y ≤ m*(X y-x₀)+C.rayDepth y := by
    let j (s : ℝ) := m*(X s-x₀) + (1-k)*C.rayDepth s
    have hj : Continuous j := (hX.sub continuous_const).const_mul m |>.add (C.rayDepth_continuous.const_mul _)
    have hdj (s : ℝ) (hsp : 0 < s) : HasDerivAt j (m*(d s).im+(1-k)*(d s).re) s := by
      have hdx : HasDerivAt X (d s).im s := by
        simpa [X,pressureRay,d,Function.comp_def] using
          Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (C.ray_deriv hsp)
      exact ((hdx.sub_const x₀).const_mul m).add ((C.rayDepth_deriv hsp).const_mul (1-k))
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hj.continuousOn
      (fun s hs => (hdj s ((interior_Icc (a := 0) (b := y) ▸ hs).1)).hasDerivWithinAt) (by
        intro s hs
        rw [interior_Icc] at hs
        have h := (Hp s hs.1 hs.2.le).1
        rcases hm with rfl | rfl <;> linarith [h.1,h.2])
    have h := hmono (left_mem_Icc.mpr hy.le) (right_mem_Icc.mpr hy.le) hy.le
    have hzero : C.rayDepth 0 = 0 := by simp [rayDepth]
    simp only [j, show X 0 = x₀ from hX0, hzero, sub_self,mul_zero,add_zero] at h
    linarith
  let m := if X y < x₀ then mL else mR
  have h := Hm m (by dsimp [m]; split <;> simp)
  have hs' := hsec (X y) (Hp y hy le_rfl).2
  change |g (X y)-g x₀-m*(X y-x₀)| ≤ η*|X y-x₀| at hs'
  have hx : |X y-x₀| ≤ C.rayRadius y := by
    have HH := Complex.abs_re_le_norm (pressureRay C.F y-C.F 0)
    simpa only [X, rayRadius,pressureRay,C.tip,apex,Complex.sub_re] using HH
  have hηA : η*A = k/2 := by dsimp [η]; field_simp
  have hR' : η*C.rayRadius y ≤ k/2*C.rayDepth y := by
    calc
      _ ≤ η*(A*C.rayDepth y) := mul_le_mul_of_nonneg_left (C.rayRadius_bounds hy).2 hη.le
      _ = _ := by rw [← mul_assoc,hηA]
  have hde : C.rayDepth y = g x₀-(pressureRay C.F y).im := by simp [rayDepth,C.tip,apex,pressureRay]
  change η*C.rayRadius y ≤ g (X y) - _
  linarith [(abs_le.mp hs').1, mul_le_mul_of_nonneg_left hx hη.le]

end CornerChart
end Muskat.Proof
