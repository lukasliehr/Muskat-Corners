module

public import Muskat.Two.SecondDifference
public import Muskat.Two.WedgeBend

@[expose] public section

/-! Spacetime isolation of equal-viscosity finite-secant corners. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff NNReal

namespace Muskat.Two

theorem close_center_fit {a b : ℝ} {S : TwoFluid (Icc a b)} {t₀ : Icc a b} {x₀ : ℝ}
    (F : FrameFamily S t₀ x₀) {t y L ε ρ p q r : ℝ} (hr : 0 < r)
    (hf : FlankFits (S.f t) y L ε ρ p q) (he : 0 ≤ ε)
    (hd : |y-(F.center r t).re| < r/4) (hρ : 3*r ≤ ρ) :
    ∃ A B : ℝ, ∀ X ∈ Icc (1:ℝ) 2, |F.graph r t X - (A+B*X)| ≤ 3*ε := by
  let v := F.center r t
  refine ⟨(S.f t y+q*(v.re-y)-v.im)/r,q,?_⟩
  intro X hx
  have ha := abs_lt.mp hd
  change -(r/4) < y-v.re ∧ y-v.re < r/4 at ha
  have h₁ : y ≤ v.re+r*X := by nlinarith [mul_le_mul_of_nonneg_left hx.1 hr.le]
  have h₂ : v.re+r*X-y ≤ 3*r := by nlinarith [mul_le_mul_of_nonneg_left hx.2 hr.le]
  have h := hf.right_point h₁ (h₂.trans hρ)
  change |(S.f t (v.re+r*X)-v.im)/r-((S.f t y+q*(v.re-y)-v.im)/r+q*X)| ≤ _
  rw [show (S.f t (v.re+r*X)-v.im)/r-((S.f t y+q*(v.re-y)-v.im)/r+q*X) =
    (S.f t (v.re+r*X)-(S.f t y+q*(v.re+r*X-y)))/r by field_simp [hr.ne']; ring,
    abs_div,abs_of_pos hr,div_le_iff₀ hr]
  exact h.trans ((mul_le_mul_of_nonneg_left h₂ he).trans_eq (by ring))

/-- Each true equal-viscosity corner excludes every distinct candidate at a
fixed radius in a neighborhood, with one tolerance chosen before the radius.
All time variables belong to the full interval subtype. -/
theorem eventIsolation {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b))
    (hμ : S.μLower = S.μUpper) {L : ℝ≥0} (e : Icc a b × ℝ) (he : IsCorner (S.f e.1) e.2) :
    ∃ ε > 0, ∀ ρ > 0, ∀ᶠ z : Icc a b × ℝ in 𝓝 e,
      (∃ p q, FlankFits (S.f z.1) z.2 L ε ρ p q) → z = e := by
  obtain ⟨F⟩ := existsFrameFamily S e.1 e.2
  obtain ⟨p,q,hpq,hw⟩ := F.exists_wedgeAt he
  let J := |q-p|
  have hJ : 0 < J := abs_pos.mpr (sub_ne_zero.mpr hpq.symm)
  obtain ⟨Rjump,hjump,hj⟩ := hw.initial_jump hpq
  obtain ⟨k,hk,d₁,hd₁,hbend⟩ := F.wedgeBend hw hpq hab hμ
  obtain ⟨d₂,hd₂,hmod⟩ := F.frameModulus hab hμ (B := 2) (by norm_num) (ε := J/512) (by positivity)
  obtain ⟨d₃,hd₃,hcent⟩ := F.centers_quarter
  let σ := min d₁ (min d₂ d₃)
  have hσ : 0 < σ := lt_min hd₁ (lt_min hd₂ hd₃)
  have hσ₁ : σ ≤ d₁ := min_le_left ..
  have hσ₂ : σ ≤ d₂ := (min_le_right ..).trans (min_le_left ..)
  have hσ₃ : σ ≤ d₃ := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨Rb,hRb,hb⟩ := hbend σ ⟨hσ,hσ₁⟩
  let ε := min (J/128) (k*σ/4)
  have heps : 0 < ε := lt_min (by positivity) (by positivity)
  have hε₁ : ε ≤ J/128 := min_le_left ..
  have hε₂ : ε ≤ k*σ/4 := min_le_right ..
  refine ⟨ε,heps,?_⟩
  intro ρ hρ
  let d := min ρ (min Rjump Rb)/16
  have hd : 0 < d := div_pos (lt_min hρ (lt_min hjump hRb)) (by norm_num)
  have hdρ : 16*d ≤ ρ := by dsimp [d]; linarith [min_le_left ρ (min Rjump Rb)]
  have hdj : 16*d ≤ Rjump := by dsimp [d]; linarith [min_le_right ρ (min Rjump Rb),min_le_left Rjump Rb]
  have hdb : 16*d ≤ Rb := by dsimp [d]; linarith [min_le_right ρ (min Rjump Rb),min_le_right Rjump Rb]
  have hpath : Continuous (fun t : Icc a b => (F.center d t).re) :=
    Complex.continuous_re.comp (show ContinuousOn (F.center d) (Icc a b) from
      fun t ht => (F.ode d hd t ht).continuousWithinAt).restrict
  have htnear := Metric.tendsto_nhds.mp ((continuous_subtype_val.comp continuous_fst).tendsto e) (σ*d) (mul_pos hσ hd)
  have hxnear := Metric.tendsto_nhds.mp (continuous_snd.tendsto e) d hd
  have hcnear := Metric.tendsto_nhds.mp ((hpath.comp continuous_fst).tendsto e) d hd
  filter_upwards [htnear,hxnear,hcnear] with z htime hspace hbig
  change |(z.1:ℝ)-e.1| < σ*d at htime
  change |z.2-e.2| < d at hspace
  change |(F.center d z.1).re-(F.center d e.1).re| < d at hbig
  rw [F.initial d hd] at hbig
  rintro ⟨p',q',hfit⟩
  by_contra hne
  by_cases ht : z.1 = e.1
  · have hxy : z.2 ≠ e.2 := fun hh => hne (Prod.ext ht hh)
    let D := |z.2-e.2|
    have hD : 0 < D := abs_pos.mpr (sub_ne_zero.mpr hxy)
    have hD' : D < d := hspace
    have hlo := hj (D/4) ⟨by positivity,by linarith⟩
    rw [ht] at hfit
    have hu := hfit.secondDiff_bound heps.le (x := e.2) (h := D/4) (D := 2*D)
      (by positivity) (by rw [abs_sub_comm]; change D/4 ≤ D; linarith)
      (by rw [abs_sub_comm]; change D+D/4 ≤ 2*D; linarith) (by linarith)
    change 3/4*J*(D/4) ≤ _ at hlo
    nlinarith [mul_le_mul_of_nonneg_right hε₁ hD.le,mul_pos hJ hD]
  let r := |(z.1:ℝ)-e.1|/σ
  have hr : 0 < r := div_pos (abs_pos.mpr (sub_ne_zero.mpr (fun vv => ht (Subtype.ext vv)))) hσ
  have hrtime : |(z.1:ℝ)-e.1| = σ*r := by dsimp [r]; field_simp
  have hrd : r < d := (div_lt_iff₀ hσ).mpr (by simpa only [mul_comm d σ] using htime)
  let D := |z.2 - (F.center r z.1).re|
  have hD0 : 0 ≤ D := abs_nonneg _
  have hγ := hcent σ ⟨hσ,hσ₃⟩ hr hrd.le z.1.2 hrtime
  have hDmax : D < 3*d := by
    have h₁ := dist_triangle4 z.2 e.2 (F.center d z.1).re (F.center r z.1).re
    simp only [Real.dist_eq] at h₁
    rw [abs_sub_comm e.2] at h₁
    change |(F.center d z.1).re-e.2| < d at hbig
    change |z.2-(F.center r z.1).re| < _
    linarith
  by_cases hsmall : D < r/4
  · obtain ⟨A,B,hAB⟩ := close_center_fit F hr hfit heps.le hsmall (by linarith)
    exact hb r ⟨hr,by linarith⟩ z.1 z.1.2 hrtime A B fun X hX =>
      (hAB X hX).trans (by linarith)
  have hD : 0 < D := (div_pos hr (by norm_num : (0:ℝ) < 4)).trans_le (le_of_not_gt hsmall)
  let R := max D r
  have hrR : r ≤ R := le_max_right .. 
  have hDR : D ≤ R := le_max_left ..
  have hRp := hr.trans_le hrR
  have hRD : R ≤ 4*D := max_le (by linarith) (by linarith [le_of_not_gt hsmall])
  have hmove : |(F.center R z.1).re-(F.center r z.1).re| ≤ D/4 := by
    rcases le_total r D with h | h
    · simpa only [R,max_eq_left h] using hcent σ ⟨hσ,hσ₃⟩ hr h z.1.2 hrtime
    · simp only [R,max_eq_right h,sub_self,abs_zero]; positivity
  let x := (F.center R z.1).re
  have hleft : D/4 ≤ |x-z.2| := by
    have hh := dist_triangle z.2 x (F.center r z.1).re
    simp only [Real.dist_eq] at hh
    rw [abs_sub_comm z.2 x] at hh
    change D ≤ |x-z.2|+|(F.center R z.1).re-(F.center r z.1).re| at hh
    linarith
  have hright : |x-z.2|+D/4 ≤ 2*D := by
    have hh := dist_triangle x (F.center r z.1).re z.2
    simp only [Real.dist_eq] at hh
    rw [abs_sub_comm (F.center r z.1).re z.2] at hh
    change |x-z.2| ≤ |(F.center R z.1).re-(F.center r z.1).re|+D at hh
    linarith
  have hu := hfit.secondDiff_bound heps.le (show 0 ≤ D/4 by positivity) hleft hright (by linarith : 2*D ≤ ρ)
  have hlo := hj (D/4) ⟨by positivity,by linarith⟩
  have htR : |(z.1:ℝ)-e.1| ≤ d₂*R := by
    rw [hrtime]
    exact mul_le_mul hσ₂ hrR hr.le hd₂.le
  have hdiff := F.secondDiff_drift hRp (h := D/4) (by positivity) (by linarith)
    (hmod hRp z.1.2 htR)
  change |secondDiff (S.f z.1) x (D/4)-secondDiff (S.f e.1) e.2 (D/4)| ≤ 4*(J/512)*R at hdiff
  change 3/4*J*(D/4) ≤ _ at hlo
  have hh := abs_sub (secondDiff (S.f z.1) x (D/4))
    (secondDiff (S.f z.1) x (D/4)-secondDiff (S.f e.1) e.2 (D/4))
  rw [sub_sub_cancel] at hh
  nlinarith [mul_le_mul_of_nonneg_right hε₁ hD.le,mul_le_mul_of_nonneg_left hRD hJ.le,mul_pos hJ hD]

/-- Equal viscosities force countability of spacetime corner events on the
full closed time interval. -/
theorem equalEvents {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b)) (hμ : S.μLower = S.μUpper) :
    {z : Icc a b × ℝ | IsCorner (S.f z.1) z.2}.Countable := by
  obtain ⟨L,hL⟩ := S.lipschitz
  apply isolatedCount hL (fun _ h => h)
  intro e he
  obtain ⟨ε,hε,h⟩ := eventIsolation (L := L) hab S hμ e he
  refine ⟨ε,hε,?_⟩
  intro ρ hρ
  filter_upwards [h ρ hρ] with z hz
  exact fun _ => hz

end Muskat.Two
