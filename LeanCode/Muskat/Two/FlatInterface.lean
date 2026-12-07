module

public import Muskat.Two.ConformalPhase
public import Muskat.Analysis.SchwarzReflection

@[expose] public section

/-! Liouville's theorem for the flat two-phase transmission system. The
upper and lower holomorphic coordinates are joined by explicit reflection;
the viscosity contrast only changes real-linear coefficients. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap Complex
open scoped Topology ContDiff ComplexConjugate

namespace Muskat.Two

theorem holomorphic_zero_of_sublinear {F : ℂ → ℂ} (hF : Differentiable ℂ F) (h0 : F 0 = 0)
    {a C : ℝ} (ha : a < 1) (h : ∀ z, 1 ≤ ‖z‖ → ‖F z‖ ≤ C*‖z‖^a) : ∀ z,F z = 0 := by
  let G := dslope F 0
  have hd : Differentiable ℂ G := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (c := (0:ℂ)) univ_mem).mpr hF.differentiableOn)
  have he : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop := by
    rw [← Metric.cobounded_eq_cocompact]; exact tendsto_norm_cobounded_atTop
  have hlim : Tendsto G (cocompact ℂ) (𝓝 0) := by
    apply squeeze_zero_norm' _ (by simpa only [mul_zero] using
      ((tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp he).const_mul C)
    filter_upwards [he.eventually_ge_atTop 1] with z hz
    have hp : 0 < ‖z‖ := zero_lt_one.trans_le hz
    have hne := norm_pos_iff.mp hp
    change ‖dslope F 0 z‖ ≤ _
    rw [dslope_of_ne _ hne,slope_def_module,norm_smul,norm_inv,h0,sub_zero,sub_zero,inv_mul_eq_div]
    calc
      _ ≤ C*‖z‖^a/‖z‖ := div_le_div_of_nonneg_right (h _ hz) hp.le
      _ = C*‖z‖^(-(1-a)) := by
        rw [show -(1-a) = a-1 by ring,Real.rpow_sub hp,Real.rpow_one,mul_div_assoc]
  have hG := hd.eq_const_of_tendsto_cocompact hlim
  intro z
  by_cases hz : z = 0
  · simpa [hz] using h0
  have hh := congrFun hG z
  change dslope F 0 z = 0 at hh
  rw [dslope_of_ne _ hz,slope_def_module,h0,sub_zero,sub_zero] at hh
  exact (smul_eq_zero.mp hh).resolve_left (inv_ne_zero hz)

def flatConductivity (l h : ℝ) (z : ℂ) : ℝ := if z.im < 0 then l else h

/-- An entire continuous weak conjugate pair for the horizontal flat
interface and two positive conductivities, normalized at the origin and
growing with exponent a<1, vanishes identically. -/
theorem flatPair_sublinear_zero {u v : ℂ → ℝ} {D : ℂ → ℂ} (hu : Continuous u) (hv : Continuous v)
    {l h : ℝ} (hl : 0 < l) (hh : 0 < h) (hU : WeakSpatialGradient u D)
    (hV : WeakSpatialGradient v (conjugateGradient (flatConductivity l h) D))
    (h0 : u 0 = 0 ∧ v 0 = 0) {a C : ℝ} (ha : a < 1)
    (hb : ∀ z, 1 ≤ ‖z‖ → |u z|+|v z| ≤ C*‖z‖^a) : ∀ z, u z = 0 ∧ v z = 0 := by
  let f (k : ℝ) (z : ℂ) : ℂ := ⟨u z,v z/k⟩
  let A := (1+h/l)/2
  let B := (1-h/l)/2
  have hA : 0 < A := by dsimp [A]; positivity
  let plus (z : ℂ) := A • f h z
  let minus (z : ℂ) := f l z - B • conj (f h (conj z))
  let F (z : ℂ) := if z.im ≤ 0 then minus z else plus z
  have cf (k) : Continuous (f k) := Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk (hv.div_const k))
  have cm : Continuous minus := (cf l).sub ((continuous_const (y := B)).smul (Complex.continuous_conj.comp ((cf h).comp Complex.continuous_conj)))
  have cp : Continuous plus := (continuous_const (y := A)).smul (cf h)
  have seam {z : ℂ} (hz : z.im = 0) : minus z = plus z := by
    simp only [minus,plus,Complex.conj_eq_iff_im.mpr hz]
    apply Complex.ext <;> simp [Complex.real_smul,f,A,B,Complex.mul_re,Complex.mul_im] <;> field_simp [hl.ne',hh.ne'] <;> ring
  have cF : Continuous F := cm.if_le cp Complex.continuous_im continuous_const (fun _ hz => seam hz)
  let U := {z : ℂ | z.im < 0}
  let V := {z : ℂ | 0 < z.im}
  have oU : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
  have oV : IsOpen V := isOpen_lt continuous_const Complex.continuous_im
  have hL : AnalyticOnNhd ℂ (f l) U := analytic_constant_phase hu hv hU hV oU hl.ne' (fun z hz => if_pos hz)
  have hH : AnalyticOnNhd ℂ (f h) V := analytic_constant_phase hu hv hU hV oV hh.ne' (fun z hz => if_neg hz.not_gt)
  have hol := analytic_across_real isOpen_univ cF.continuousOn (by
    intro z _ hn
    rcases lt_or_gt_of_ne hn with lower | h'
    · have hcz : conj z ∈ V := by change 0 < -z.im; linarith
      have hd : DifferentiableAt ℂ (conj ∘ f h ∘ conj) z :=
        differentiableAt_conj_conj_iff.mpr (hH _ hcz).differentiableAt
      have hM : DifferentiableAt ℂ minus z := (hL _ lower).differentiableAt.sub (hd.const_smul B)
      apply hM.congr_of_eventuallyEq
      filter_upwards [oU.mem_nhds lower] with z hz using if_pos (show z.im ≤ 0 from hz.le)
    · apply ((hH z h').differentiableAt.const_smul A).congr_of_eventuallyEq
      filter_upwards [oV.mem_nhds h'] with z hz using if_neg (show ¬z.im ≤ 0 from hz.not_ge))
  have hFn : Differentiable ℂ F := fun z => (hol z (mem_univ _)).differentiableAt
  have hzero : F 0 = 0 := by
    have he (k : ℝ) : f k 0 = 0 := by apply Complex.ext <;> simp [f,h0.1,h0.2]
    simp [F,minus,he]
  let T (k : ℝ) := 1+|k⁻¹|
  have hbound (k : ℝ) (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖f k z‖ ≤ T k*(C*‖z‖^a) := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    change |u z|+|v z/k| ≤ _
    rw [div_eq_mul_inv,abs_mul]
    have hT : 0 ≤ T k := by dsimp [T]; positivity
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb z hz) hT)
    dsimp [T]; nlinarith [mul_nonneg (abs_nonneg (u z)) (abs_nonneg k⁻¹),abs_nonneg (v z)]
  let K := (|A| * T h+T l+|B| * T h)*C
  have hCg : 0 ≤ C := by
    have hh := hb 1 (by simp)
    simp only [norm_one,Real.one_rpow,mul_one] at hh
    exact (add_nonneg (abs_nonneg _) (abs_nonneg _)).trans hh
  have hglob (z : ℂ) (hz : 1 ≤ ‖z‖) : ‖F z‖ ≤ K*‖z‖^a := by
    let P := C*‖z‖^a
    have hP : 0 ≤ P := mul_nonneg hCg (Real.rpow_nonneg (norm_nonneg _) _)
    have hTh : 0 ≤ T h := by dsimp [T]; positivity
    have hTl : 0 ≤ T l := by dsimp [T]; positivity
    have hvP : 0 ≤ |B| * T h*P := by positivity
    have haP : 0 ≤ |A| * T h*P := by positivity
    by_cases hz' : z.im ≤ 0
    · dsimp only [F]; rw [if_pos hz']
      apply (norm_sub_le ..).trans
      rw [norm_smul,Real.norm_eq_abs,Complex.norm_conj]
      have h1 := hbound l z hz
      have h2 := hbound h (conj z) (by simpa using hz)
      rw [Complex.norm_conj] at h2
      have hm := mul_le_mul_of_nonneg_left h2 (abs_nonneg B)
      change ‖f l z‖ + |B| * ‖f h (conj z)‖ ≤ _
      dsimp only [K,P] at *
      nlinarith
    · dsimp only [F]; rw [if_neg hz']
      change ‖A • f h z‖ ≤ _
      rw [norm_smul,Real.norm_eq_abs]
      have hh := mul_le_mul_of_nonneg_left (hbound h z hz) (abs_nonneg A)
      dsimp only [K,P] at *
      nlinarith [mul_nonneg hTl hP]
  have hVan := holomorphic_zero_of_sublinear hFn hzero ha hglob
  have hupp (z : ℂ) (hz : 0 ≤ z.im) : f h z = 0 := by
    have e : F z = plus z := by
      by_cases hh' : z.im ≤ 0
      · exact (if_pos hh').trans (seam (le_antisymm hh' hz))
      · exact if_neg hh'
    have hh' := hVan z
    rw [e] at hh'
    exact (smul_eq_zero.mp hh').resolve_left hA.ne'
  intro z
  by_cases hz : 0 ≤ z.im
  · have hh' := hupp z hz
    exact ⟨congrArg Complex.re hh', (div_eq_zero_iff.mp (congrArg Complex.im hh')).resolve_right hh.ne'⟩
  · have hcz : 0 ≤ (conj z).im := by simp; exact (le_of_not_ge hz)
    have hh' := hVan z
    simp only [F,if_pos (le_of_not_ge hz),minus,hupp _ hcz,map_zero,smul_zero,sub_zero] at hh'
    exact ⟨congrArg Complex.re hh', (div_eq_zero_iff.mp (congrArg Complex.im hh')).resolve_right hl.ne'⟩

end Muskat.Two
