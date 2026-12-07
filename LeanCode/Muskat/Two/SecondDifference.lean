module

public import Muskat.Two.WedgeMoment

@[expose] public section

/-! Scale comparisons and second-difference estimates for corner isolation. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def secondDiff (g : ℝ → ℝ) (x h : ℝ) := g (x+h)-2*g x+g (x-h)

theorem FlankFits.left_point {g : ℝ → ℝ} {y L ε ρ p q : ℝ}
    (h : FlankFits g y L ε ρ p q) {x : ℝ} (hx : x ≤ y) (hd : y-x ≤ ρ) :
    |g x-(g y+p*(x-y))| ≤ ε*(y-x) := by
  rcases hx.eq_or_lt with rfl | hh
  · simp
  have ha := (h.2.2 (y-x) ⟨sub_pos.mpr hh,hd⟩).1
  rw [sub_sub_cancel] at ha
  rw [show g x-(g y+p*(x-y)) = -(g y-g x-p*(y-x)) by ring,abs_neg]
  exact ha

theorem FlankFits.right_point {g : ℝ → ℝ} {y L ε ρ p q : ℝ}
    (h : FlankFits g y L ε ρ p q) {x : ℝ} (hx : y ≤ x) (hd : x-y ≤ ρ) :
    |g x-(g y+q*(x-y))| ≤ ε*(x-y) := by
  rcases hx.eq_or_lt with rfl | hh
  · simp
  have ha := (h.2.2 (x-y) ⟨sub_pos.mpr hh,hd⟩).2
  rw [add_sub_cancel] at ha
  rw [show g x-(g y+q*(x-y)) = g x-g y-q*(x-y) by ring]
  exact ha

/-- An affine fit on the flank containing all three points controls their
second difference by four times the maximal pointwise error. -/
theorem FlankFits.secondDiff_bound {g : ℝ → ℝ} {y L ε ρ p q : ℝ}
    (hf : FlankFits g y L ε ρ p q) (he : 0 ≤ ε) {x h D : ℝ} (hh : 0 ≤ h)
    (hside : h ≤ |x-y|) (hsize : |x-y|+h ≤ D) (hD : D ≤ ρ) :
    |secondDiff g x h| ≤ 4*ε*D := by
  have bound (m : ℝ) (hfit : ∀ v ∈ Icc (x-h) (x+h), |g v-(g y+m*(v-y))| ≤ ε*D) :
      |secondDiff g x h| ≤ 4*ε*D := by
    have hl := abs_le.mp (hfit (x-h) ⟨le_rfl,by linarith⟩)
    have hc := abs_le.mp (hfit x ⟨by linarith,by linarith⟩)
    have hr := abs_le.mp (hfit (x+h) ⟨by linarith,le_rfl⟩)
    apply abs_le.mpr
    dsimp [secondDiff]
    constructor <;> linarith
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr hxy)] at hside hsize
    apply bound p
    intro v hv
    have hh' : y-v ≤ D := by linarith [hv.1]
    exact (hf.left_point (by linarith [hv.2]) (hh'.trans hD)).trans (mul_le_mul_of_nonneg_left hh' he)
  · rw [abs_of_nonneg (sub_nonneg.mpr hyx)] at hside hsize
    apply bound q
    intro v hv
    have hh' : v-y ≤ D := by linarith [hv.2]
    exact (hf.right_point (by linarith [hv.1]) (hh'.trans hD)).trans (mul_le_mul_of_nonneg_left hh' he)

namespace FrameFamily

variable {a b : ℝ} {S : TwoFluid (Icc a b)} {t₀ : Icc a b} {x₀ : ℝ}

theorem scaled_secondDiff (F : FrameFamily S t₀ x₀) {r : ℝ} (hr : 0 < r) (t h : ℝ) :
    secondDiff (S.f t) (F.center r t).re h = r*secondDiff (F.graph r t) 0 (h/r) := by
  simp only [secondDiff,graph,scaledHeight,zero_add,zero_sub,mul_zero,add_zero,mul_neg,
    mul_div_cancel₀ _ hr.ne',← sub_eq_add_neg]
  field_simp [hr.ne']
  ring

theorem WedgeAt.initial_jump {F : FrameFamily S t₀ x₀} {p q : ℝ} (hW : F.WedgeAt p q) (hpq : p ≠ q) :
    ∃ h₀ > 0, ∀ h ∈ Ioc 0 h₀, 3/4*|q-p| * h ≤ |secondDiff (S.f t₀) x₀ h| := by
  have hp := hW.initial_at (-1)
  have hq := hW.initial_at 1
  have hl : Tendsto (fun h => secondDiff (S.f t₀) x₀ h/h) (𝓝[>] 0) (𝓝 (q-p)) := by
    apply (show Tendsto (fun h => F.graph h t₀ 1+F.graph h t₀ (-1)) (𝓝[>] 0) (𝓝 (q-p)) by
      simpa [wedge,sub_eq_add_neg,show ¬(1:ℝ)<0 by norm_num] using hq.add hp).congr'
    filter_upwards [self_mem_nhdsWithin] with h hh
    rw [F.graph_initial (show 0<h from hh),F.graph_initial hh]
    simp only [mul_one,mul_neg_one,← sub_eq_add_neg,secondDiff]
    ring
  have hpos := abs_pos.mpr (sub_ne_zero.mpr hpq.symm)
  obtain ⟨h,hh,hd⟩ := (nhdsGT_basis_Ioc (0:ℝ)).eventually_iff.mp
    (hl.abs.eventually_const_lt (show 3/4*|q-p| < |q-p| by linarith))
  refine ⟨h,hh,?_⟩
  intro r hr
  have hx := hd hr
  rw [abs_div,abs_of_pos hr.1,lt_div_iff₀ hr.1] at hx
  exact hx.le

theorem secondDiff_drift (F : FrameFamily S t₀ x₀) {r h ε t : ℝ} (hr : 0 < r) (hh : 0 ≤ h)
    (hs : h ≤ 2*r) (hF : ∀ x : ℝ, |x| ≤ 2 → |F.graph r t x - F.graph r t₀ x| < ε) :
    |secondDiff (S.f t) (F.center r t).re h-secondDiff (S.f t₀) x₀ h| ≤ 4*ε*r := by
  have he := F.scaled_secondDiff hr (t₀:ℝ) h
  rw [F.initial r hr] at he
  rw [F.scaled_secondDiff hr t h,he,← mul_sub,abs_mul,abs_of_pos hr]
  have hb : |h/r| ≤ 2 := by rw [abs_of_nonneg (div_nonneg hh hr.le),div_le_iff₀ hr]; exact hs
  have h₁ := abs_lt.mp (hF (h/r) hb)
  have h₂ := abs_lt.mp (hF 0 (by simp))
  have h₃ := abs_lt.mp (hF (-(h/r)) (by simpa using hb))
  rw [mul_comm (4*ε)]
  apply mul_le_mul_of_nonneg_left _ hr.le
  apply abs_le.mpr
  simp only [secondDiff,zero_add,zero_sub]
  constructor <;> linarith

/-- When elapsed time is σr, all coarser scale-R centers differ from the
scale-r center by at most R/4, for a uniform choice of σ. -/
theorem centers_quarter (F : FrameFamily S t₀ x₀) :
    ∃ d > 0, ∀ σ ∈ Ioc 0 d, ∀ {r R t : ℝ}, 0 < r → r ≤ R → t ∈ Icc a b →
      |t-t₀| = σ*r → |(F.center R t).re-(F.center r t).re| ≤ R/4 := by
  obtain ⟨L,hL⟩ := S.lipschitz
  let c := equalStreamCoeff S
  let A := |c| * (2*volume.real (Metric.ball (0:ℂ) 1))
  let B := |c| * (2*Real.pi*((L:ℝ)+1))
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let d := min 1 (1/(4*(A*Real.exp B+1)))
  have hd : 0 < d := lt_min zero_lt_one (by positivity)
  refine ⟨d,hd,?_⟩
  intro σ hσ r R t hr hR ht htime
  have hRp := hr.trans_le hR
  have hσA := mul_nonneg hσ.1.le hA
  have hσAR := mul_nonneg hσA hRp.le
  have hcomp := movingCenter_comparison S c hr hR hL (F.ode r hr) (F.ode R hRp) t₀.2 ht
    ((F.initial r hr).trans (F.initial R hRp).symm)
  rw [htime,dist_comm,dist_eq_norm] at hcomp
  have hs : σ ≤ 1 := hσ.2.trans (min_le_left ..)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hRp hr)
  have hlog' : r*Real.log (R/r) ≤ R := by
    have hh := mul_le_mul_of_nonneg_left hlog hr.le
    rw [mul_sub,mul_div_cancel₀ _ hr.ne'] at hh
    linarith
  have harg : σ*r*(B/R) ≤ B := by
    rw [← mul_div_assoc,div_le_iff₀ hRp]
    have hh := mul_le_mul_of_nonneg_right hs hr.le
    rw [one_mul] at hh
    nlinarith [mul_le_mul_of_nonneg_right (hh.trans hR) hB]
  have hcoef : σ*(A*Real.exp B) ≤ 1/4 := by
    have ht' := (le_div_iff₀ (by positivity : 0<4*(A*Real.exp B+1))).mp (hσ.2.trans (min_le_right ..))
    nlinarith [hσ.1]
  have he : |(F.center R t).re-(F.center r t).re| ≤ ‖F.center R t - F.center r t‖ := by
    simpa only [Complex.sub_re] using Complex.abs_re_le_norm (F.center R t-F.center r t)
  apply he.trans (hcomp.trans ?_)
  change σ*r*(|c| * (2*volume.real (Metric.ball (0:ℂ) 1)*Real.log (R/r))) *
    Real.exp (σ*r*(B/R)) ≤ R/4
  calc
    _ = (σ*A)*(r*Real.log (R/r))*Real.exp (σ*r*(B/R)) := by dsimp [A]; ring
    _ ≤ (σ*A)*R*Real.exp (σ*r*(B/R)) := by gcongr
    _ ≤ (σ*A)*R*Real.exp B := by gcongr
    _ ≤ R/4 := by nlinarith [mul_le_mul_of_nonneg_right hcoef hRp.le]

end FrameFamily

end Muskat.Two
