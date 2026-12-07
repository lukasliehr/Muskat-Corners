module

public import Muskat.One.ChartHomeomorph
public import Muskat.Analysis.HalfAnnulus

@[expose] public section

/-! Boundary angles of a graph chart, obtained from its horizontal chord quotients. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

/-- Argument of the closed lower half-plane, with branch cut along the upward vertical ray. -/
def lowerAngle (z : ℂ) : ℝ := (Complex.I*z).arg - π/2

theorem lowerAngle_harmonic {z : ℂ} (hz : z.im < 0) : HarmonicAt lowerAngle z := by
  have ha := (analyticAt_clog (show Complex.I*z ∈ Complex.slitPlane from
    Or.inl (by simp [hz]))).comp (show AnalyticAt ℂ (fun w : ℂ => Complex.I*w) z by fun_prop)
  unfold lowerAngle
  simpa only [Pi.sub_def, Function.comp_apply, Complex.log_im] using
    ha.harmonicAt_im.sub (harmonicAt_const (π/2))

theorem lowerAngle_continuousAt {z : ℂ} (hi : z.im ≤ 0) (hn : z ≠ 0) :
    ContinuousAt lowerAngle z := by
  have hm : Complex.I*z ∈ Complex.slitPlane := by
    by_cases h : z.im = 0
    · right
      simp only [Complex.I_mul_im]
      exact fun he => hn (Complex.ext he h)
    · left; simp [lt_of_le_of_ne hi h]
  exact ((Complex.continuousAt_arg hm).comp (continuous_const.mul continuous_id).continuousAt).sub
    continuousAt_const

theorem lowerAngle_ofReal_pos {x : ℝ} (hx : 0 < x) : lowerAngle x = 0 := by
  simp [lowerAngle, Complex.arg_mul_real hx]

theorem lowerAngle_ofReal_neg {x : ℝ} (hx : x < 0) : lowerAngle x = -π := by
  have he : Complex.I*(x : ℂ) = (-Complex.I)*(-x : ℝ) := by push_cast; ring
  rw [lowerAngle, he, Complex.arg_mul_real (neg_pos.mpr hx), Complex.arg_neg_I]
  ring

theorem abs_lowerAngle_le (z : ℂ) : |lowerAngle z| ≤ 2*π := by
  unfold lowerAngle
  apply abs_le.mpr
  constructor <;> linarith [Complex.neg_pi_lt_arg (Complex.I*z), Complex.arg_le_pi (Complex.I*z), Real.pi_pos]

theorem arg_eq_arctan_of_re_pos {z : ℂ} (hz : 0 < z.re) : z.arg = arctan (z.im/z.re) := by
  rw [← Complex.tan_arg, Real.arctan_tan]
  · exact Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hz)
  · exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hz)

/-- Chart properties used in the angle argument. -/
structure CornerChart (g : ℝ → ℝ) (x₀ : ℝ) where
  F : ℂ ≃ₜ ℂ
  tip : F 0 = apex g x₀
  analytic : AnalyticOnNhd ℂ F {z | z.im < 0}
  real_boundary : ∀ t : ℝ, (F t).im = g (F t).re
  deriv_re : ∀ z : ℂ, z.im < 0 → 0 < (deriv F z).re
  slopeBound : ℝ≥0
  deriv_slope : ∀ z : ℂ, z.im < 0 → |(deriv F z).im| ≤ slopeBound * (deriv F z).re

theorem exists_cornerChart_for_coordinate {S : OneFluid} {x₀ : ℝ} {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) :
    ∃ C : CornerChart (S.f 0) x₀, EqOn F C.F {w | w.im < 0} := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨A,h₀,hb,hd,_,hP,hs,hle⟩ := exists_normalized_pressure_chart hL hH (S.pressure 0 le_rfl) x₀
  let C : CornerChart (S.f 0) x₀ := ⟨A,h₀,hd,hs,fun z hz => (hle z hz).1,L,fun z hz => (hle z hz).2⟩
  exact ⟨C,pressureCoordinate_unique hF (show IsPressureCoordinate S x₀ A from
    ⟨hd.differentiableOn,hb,h₀,A.continuous.continuousWithinAt,fun w hw => hP w hw⟩)⟩

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem horizontal_line (a : ℂ) (t : ℝ) (ha : a.im < 0) :
    HasDerivAt (fun s : ℝ => C.F (a + s)) (deriv C.F (a+t)) t := by
  have hD := ((C.analytic (a+t) (by simpa using ha)).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have hl : HasDerivAt (fun s : ℝ => a + (s : ℂ)) 1 t :=
    Complex.ofRealCLM.hasFDerivAt.hasDerivAt.const_add a
  simpa [Function.comp_def] using hD.comp_hasDerivAt t hl

theorem horizontal_strictMono (a : ℂ) (ha : a.im < 0) :
    StrictMono (fun s : ℝ => (C.F (a+s)).re) := by
  apply strictMono_of_deriv_pos
  intro t
  have he := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (C.horizontal_line a t ha)).deriv
  simpa only [Function.comp_def, Complex.reCLM_apply] using he ▸ C.deriv_re (a+t) (by simpa using ha)

theorem boundary_strictMono : StrictMono (fun t : ℝ => (C.F t).re) := by
  intro x y hxy
  have hle : (C.F x).re ≤ (C.F y).re := by
    have H (t : ℝ) : Continuous (fun s : ℝ => (C.F ((s : ℂ)*Complex.I+t)).re) := by fun_prop
    apply le_of_tendsto_of_tendsto (f := fun s : ℝ => (C.F ((s : ℂ)*Complex.I+x)).re)
      (g := fun s : ℝ => (C.F ((s : ℂ)*Complex.I+y)).re) (b := 𝓝[<] (0 : ℝ))
      (by simpa using (H x).continuousAt.continuousWithinAt.tendsto (x := 0))
      (by simpa using (H y).continuousAt.continuousWithinAt.tendsto (x := 0))
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (C.horizontal_strictMono ((s : ℂ)*Complex.I) (by simpa using hs) hxy).le
  apply lt_of_le_of_ne hle
  intro he
  have H := C.F.injective (Complex.ext he (by rw [C.real_boundary, C.real_boundary, he]))
  exact hxy.ne (Complex.ofReal_injective H)

def chord (h : ℝ) (z : ℂ) := (C.F (z+h)-C.F z)/(h : ℂ)

theorem chord_re_pos {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.im ≤ 0) :
    0 < (C.chord h z).re := by
  change 0 < ((C.F (z+h)-C.F z)/(h : ℂ)).re
  rw [Complex.div_ofReal_re, Complex.sub_re]
  apply div_pos _ hh
  apply sub_pos.mpr
  rcases hz.lt_or_eq with hi | hi
  · simpa using C.horizontal_strictMono z hi hh
  · have he : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hi)
    have H := C.boundary_strictMono (show z.re < z.re+h by linarith)
    simpa only [Complex.ofReal_add, ← he] using H

theorem chord_tendsto {z : ℂ} (hz : z.im < 0) :
    Tendsto (fun h => C.chord h z) (𝓝[>] (0 : ℝ)) (𝓝 (deriv C.F z)) := by
  have ht := (C.horizontal_line z 0 hz).tendsto_slope_zero_right
  simpa [chord, div_eq_inv_mul, Complex.real_smul] using ht

theorem chord_arg_harmonic {h : ℝ} (hh : 0 < h) :
    HarmonicOnNhd (fun z => (C.chord h z).arg) {w | w.im < 0} := by
  intro z hz
  have ha : AnalyticAt ℂ (C.chord h) z :=
    (((C.analytic (z+h) (by simpa using hz)).comp (f := fun w : ℂ => w+h) (show AnalyticAt ℂ (fun w : ℂ => w+h) z by fun_prop)).sub
      (C.analytic z hz)).div_const
  simpa only [Function.comp_apply, Complex.log_im] using
    ((analyticAt_clog (Or.inl (C.chord_re_pos hh (le_of_lt hz)))).comp ha).harmonicAt_im

theorem chord_arg_continuous {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.im ≤ 0) :
    ContinuousAt (fun z => (C.chord h z).arg) z := by
  have hc : Continuous (C.chord h) := ((C.F.continuous.comp (continuous_id.add continuous_const)).sub
    C.F.continuous).div_const _
  exact (Complex.continuousAt_arg (Or.inl (C.chord_re_pos hh hz))).comp hc.continuousAt

/-- Each real chord angle is a secant angle of the physical graph. -/
theorem chord_arg_real (x : ℝ) {h : ℝ} (hh : 0 < h) :
    (C.chord h (x : ℂ)).arg =
      arctan ((g (C.F ((x+h : ℝ) : ℂ)).re - g (C.F (x : ℂ)).re) /
        ((C.F ((x+h : ℝ) : ℂ)).re - (C.F (x : ℂ)).re)) := by
  rw [arg_eq_arctan_of_re_pos (C.chord_re_pos hh (le_refl (0 : ℝ)))]
  congr 1
  simp only [chord, ← Complex.ofReal_add, Complex.div_ofReal_re, Complex.div_ofReal_im,
    Complex.sub_re, Complex.sub_im, C.real_boundary]
  field_simp

theorem secant_angles {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    {ε : ℝ} (hε : 0 < ε) : ∃ d > 0, ∀ u v : ℝ, u < v → x₀-d < u → v < x₀+d →
    (x₀ < u → |arctan ((g v-g u)/(v-u)) - arctan mR| ≤ ε) ∧
    (v < x₀ → |arctan ((g v-g u)/(v-u)) - arctan mL| ≤ ε) := by
  obtain ⟨⟨t,ht,htg⟩,hL,hR⟩ := hs
  have H (m : ℝ) {s : Set ℝ} (h : Tendsto (deriv g) (𝓝[s] x₀) (𝓝 m)) :
      ∀ᶠ x in 𝓝 x₀, x ∈ s → |arctan (deriv g x)-arctan m| < ε := by
    apply eventually_nhdsWithin_iff.mp
    simpa [Real.dist_eq, Function.comp_def] using
      (Metric.tendsto_nhds.mp (continuous_arctan.continuousAt.tendsto.comp h) ε hε)
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_ball.eventually_iff.mp ((H mL hL).and (H mR hR))
  let d := min t r
  have hdt : d ≤ t := min_le_left _ _
  have hdr : d ≤ r := min_le_right _ _
  refine ⟨d,lt_min ht hr,?_⟩
  intro u v huv hu hv
  have mvt (hv' : Ioo u v ⊆ Ioo (x₀-t) x₀ ∪ Ioo x₀ (x₀+t)) :=
    exists_deriv_eq_slope g huv hg.continuousOn ((htg.differentiableOn (by decide)).mono hv')
  have hclose {w : ℝ} (hw : w ∈ Ioo u v) : w ∈ ball x₀ r :=
    mem_ball.mpr (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1,hw.2])
  constructor
  · intro hu'
    obtain ⟨w,hw,hm⟩ := mvt (fun w hw => Or.inr ⟨hu'.trans hw.1, by linarith [hw.2]⟩)
    rw [← hm]
    exact ((hball (hclose hw)).2 (hu'.trans hw.1)).le
  · intro hv'
    obtain ⟨w,hw,hm⟩ := mvt (fun w hw => Or.inl ⟨by linarith [hw.1],hw.2.trans hv'⟩)
    rw [← hm]
    exact ((hball (hclose hw)).1 (hw.2.trans hv')).le

/-- The transition of horizontal chord directions between the two flank angles
is controlled on real annuli before the chord length tends to zero. -/
theorem chord_boundary_phase {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    {ε : ℝ} (hε : 0 < ε) : ∃ R > 0, ∀ δ > 0, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x : ℝ,
      δ ≤ |x| → |x| ≤ R →
      |(C.chord h (x : ℂ)).arg - ((arctan mR-arctan mL)/π) * lowerAngle x - arctan mR| ≤ ε := by
  obtain ⟨d,hd,hsec⟩ := secant_angles hg hs hε
  let X (t : ℝ) := (C.F t).re
  have hX0 : X 0 = x₀ := by simp [X,C.tip,apex]
  have hc : Continuous X := Complex.continuous_re.comp (C.F.continuous.comp Complex.continuous_ofReal)
  obtain ⟨b,hb,hbX⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := 0)) d hd
  refine ⟨b/3, by positivity, ?_⟩
  intro δ hδ
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (lt_min hδ (by positivity : 0 < b/3)))]
    with h hh hsmall x hx hR
  change 0 < h at hh
  change h < min δ (b/3) at hsmall
  have hxh : x < x+h := lt_add_of_pos_right _ hh
  have hxX := C.boundary_strictMono hxh
  have h1 := hbX (x := x) (by rw [Real.dist_eq, sub_zero]; linarith)
  have h2 := hbX (x := x+h) (by
    rw [Real.dist_eq, sub_zero]
    linarith [abs_add_le x h, abs_of_pos hh, hsmall.trans_le (min_le_right _ _)])
  simp only [Real.dist_eq, hX0, abs_lt] at h1 h2
  have hsec' := hsec (X x) (X (x+h)) hxX (by linarith [h1.1]) (by linarith [h2.2])
  rw [C.chord_arg_real x hh]
  rcases le_or_gt 0 x with hx' | hx'
  · have hxpos : 0 < x := by rw [abs_of_nonneg hx'] at hx; exact hδ.trans_le hx
    rw [lowerAngle_ofReal_pos hxpos, mul_zero, sub_zero]
    exact hsec'.1 (hX0 ▸ C.boundary_strictMono hxpos)
  · have hxneg : x+h < 0 := by rw [abs_of_neg hx'] at hx; linarith [hsmall.trans_le (min_le_left _ _)]
    rw [lowerAngle_ofReal_neg hx']
    have hId : ∀ a : ℝ, a - ((arctan mR-arctan mL)/π)*(-π)-arctan mR = a-arctan mL :=
      fun a => by field_simp; ring
    rw [hId]
    exact hsec'.2 (hX0 ▸ C.boundary_strictMono hxneg)

/-- The angular asymptotic for the actual conformal derivative at a corner. -/
theorem derivative_phase {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    Tendsto (fun z => (deriv C.F z).arg - ((arctan mR-arctan mL)/π) * lowerAngle z)
      (𝓝[{w : ℂ | w.im < 0}] 0) (𝓝 (arctan mR)) := by
  let b := (arctan mR-arctan mL)/π
  let q (h : ℝ) (z : ℂ) := (C.chord h z).arg - b*lowerAngle z - arctan mR
  let f (z : ℂ) := (deriv C.F z).arg - b*lowerAngle z - arctan mR
  have H : Tendsto f (𝓝[{w : ℂ | w.im < 0}] 0) (𝓝 0) := by
    apply tendsto_halfPlane_tip_of_approx (u := q) (l := 𝓝[>] (0 : ℝ))
      (M := π + |b| * (2*π) + |arctan mR|) (by positivity)
    · filter_upwards [self_mem_nhdsWithin] with h hh
      change 0 < h at hh
      have hharm : HarmonicOnNhd (q h) {w : ℂ | w.im < 0} := fun w hw =>
        (((C.chord_arg_harmonic hh w hw).sub ((lowerAngle_harmonic hw).const_smul (c := b))).sub
          (harmonicAt_const _))
      refine ⟨hharm, fun w hw => (((C.chord_arg_continuous hh hw.1).sub
        (continuousAt_const.mul (lowerAngle_continuousAt hw.1 hw.2))).sub continuousAt_const).continuousWithinAt,
        fun w _ _ => ?_⟩
      change |(C.chord h w).arg-b*lowerAngle w-arctan mR| ≤ _
      have h1 := abs_sub (C.chord h w).arg (b*lowerAngle w)
      have h2 := abs_sub ((C.chord h w).arg-b*lowerAngle w) (arctan mR)
      rw [abs_mul] at h1
      linarith [Complex.abs_arg_le_pi (C.chord h w),
        mul_le_mul_of_nonneg_left (abs_lowerAngle_le w) (abs_nonneg b)]
    · intro w hw
      apply Tendsto.sub _ tendsto_const_nhds
      apply Tendsto.sub _ tendsto_const_nhds
      exact (Complex.continuousAt_arg (Or.inl (C.deriv_re w hw))).tendsto.comp (C.chord_tendsto hw)
    · exact fun ε hε => C.chord_boundary_phase hg hs hε
  simpa only [f, sub_add_cancel, zero_add] using H.add_const (arctan mR)

end CornerChart
end Muskat.Proof
