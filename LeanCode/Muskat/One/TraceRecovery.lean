module

public import Muskat.One.PinLipschitz
public import Muskat.One.Trace

@[expose] public section

/-! # Recovering the trace height from its integral -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

/-- A trace above height H along a parameter interval whose length is
proportional to |u| contributes a definite multiple of H/|u|. -/
theorem trace_interval_lower {f : ℝ → ℝ} (hi : Integrable (fun x => f x/x^2)) (hn : ∀ x, 0 ≤ f x)
    {u H γ : ℝ} (hu : 0 < |u|) (hH : 0 ≤ H) (hγ : 0 < γ) (hγ' : γ ≤ 1/2)
    (h : ∀ v ∈ Icc u (u+γ*|u|), H ≤ f v) :
    γ*H/(4*|u|) ≤ traceMoment f := by
  let v := u+γ*|u|
  let J := Ioc u v
  have huv : u < v := lt_add_of_pos_right _ (mul_pos hγ hu)
  have hlo (a : ℝ) (ha : a ∈ Icc u v) : H/(4*u^2) ≤ f a/a^2 := by
    have H₁ : |a-u| ≤ γ*|u| := by rw [abs_of_nonneg (sub_nonneg.mpr ha.1)]; dsimp [v] at ha; linarith [ha.2]
    have H₂ : |a| ≤ 2*|u| := by
      have hh := abs_add_le (a-u) u
      rw [sub_add_cancel] at hh
      nlinarith [mul_le_mul_of_nonneg_right hγ' hu.le]
    have ha₀ : a ≠ 0 := by
      rintro rfl
      simp only [zero_sub,abs_neg] at H₁
      nlinarith [mul_le_mul_of_nonneg_right hγ' hu.le]
    have hsq := (sq_le_sq₀ (abs_nonneg a) (by positivity)).mpr H₂
    simp only [mul_pow,sq_abs] at hsq
    exact div_le_div₀ (hn _) (h a ha) (sq_pos_of_ne_zero ha₀) (by linarith)
  have H' := intervalIntegral.integral_mono_on huv.le (f := fun _ => H/(4*u^2)) intervalIntegrable_const
    hi.intervalIntegrable hlo
  rw [intervalIntegral.integral_const,smul_eq_mul,intervalIntegral.integral_of_le huv.le] at H'
  have hl := setIntegral_le_integral hi (ae_of_all _ fun a => div_nonneg (hn a) (sq_nonneg _)) (s := J)
  apply le_trans _ (H'.trans hl)
  dsimp only [v]
  rw [show u^2=|u|^2 from (sq_abs u).symm]
  field_simp [hu.ne']; ring_nf; exact le_rfl

/-- A point with a large boundary value forces a definite trace moment.
The chart hypotheses give the image radius and the squared displacement
on a short parameter interval. -/
theorem large_boundary_value_uniform {d K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    ∃ c > 0, ∀ {e ρ s k : ℝ} (he : 0 < e) (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (heρ : e < ρ/4) (hk : 0 < k) (hk' : k ≤ 1) {b : RealField} (v : DiskObstacle e s b)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ k^2*‖z‖^2), ∀ {G : ℝ → ℂ} {f : ℝ → ℝ}, Integrable (fun x => f x/x^2) → (∀ x, 0 ≤ f x) →
      ∀ {u : ℝ}, 0 < |u| → 0 < ‖G u‖ → ‖G u‖ < ρ/4 →
        (∀ x ∈ Icc u (u+|u|/2), f x = v.value (G x) ∧
          dist (G x) (G u)^2 ≤ K*((x-u)/|u|)*‖G u‖^2) →
        d*‖G u‖^2 ≤ v.value (G u) → c*‖G u‖^2/|u| ≤ traceMoment f := by
  let η := min (1/4) (d/2560)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hη' : η ≤ 1/4 := min_le_left .. 
  have hηd : 2560*η ≤ d := by have H := (le_div_iff₀ (by norm_num : (0:ℝ)<2560)).mp (min_le_right (1/4:ℝ) (d/2560)); dsimp [η]; linarith
  let γ := min (1/2) (η^2/K)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ' : γ ≤ 1/2 := min_le_left ..
  have hγK : γ*K ≤ η^2 := (le_div_iff₀ hK).mp (min_le_right ..)
  refine ⟨γ*d/8,by positivity,?_⟩
  intro e ρ s k he hρ hr heρ hk hk' b v hb H G f hi hn u hu hgu hρu hG hhigh
  have HH := trace_interval_lower hi hn hu (H := d*‖G u‖^2/2) (by positivity) hγ hγ' (by
    intro x hx
    have hx' : x ∈ Icc u (u+|u|/2) := ⟨hx.1,by nlinarith [hx.2,mul_le_mul_of_nonneg_right hγ' hu.le]⟩
    obtain ⟨hfx,hh⟩ := hG x hx'
    have hxy : (x-u)/|u| ≤ γ := (div_le_iff₀ hu).mpr (by linarith [hx.2])
    have hdist : dist (G x) (G u) ≤ η*‖G u‖ := by
      apply (sq_le_sq₀ dist_nonneg (mul_nonneg hη.le hgu.le)).mp
      apply hh.trans
      nlinarith only [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy hK.le) (sq_nonneg ‖G u‖),
        mul_le_mul_of_nonneg_right hγK (sq_nonneg ‖G u‖)]
    have him : G x ∈ ball (G u) (‖G u‖/2) := mem_ball.mpr (hdist.trans_lt (by nlinarith [mul_le_mul_of_nonneg_right hη' hgu.le]))
    have hl := pin_local_lipschitz he hρ hr heρ hk hk' v hb H hgu hρu
      (G u) (mem_ball_self (half_pos hgu)) (G x) him
    rw [dist_comm] at hl
    have hdiff := (le_abs_self (v.value (G u)-v.value (G x))).trans hl
    rw [hfx]
    have hl₁ := mul_le_mul_of_nonneg_left hdist (show 0 ≤ 1280*k*‖G u‖ by positivity)
    have hl₂ := mul_le_mul_of_nonneg_right hk' (show 0 ≤ 1280*η*‖G u‖^2 by positivity)
    have hl₃ := mul_le_mul_of_nonneg_right hηd (sq_nonneg ‖G u‖)
    nlinarith only [hdiff,hl₁,hl₂,hl₃,hhigh])
  exact HH.trans' (le_of_eq (by ring))

theorem large_boundary_value {e ρ s k : ℝ} (he : 0 < e) (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (heρ : e < ρ/4) (hk : 0 < k) (hk' : k ≤ 1) {b : RealField} (v : DiskObstacle e s b)
    (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ k^2*‖z‖^2)
    {d K : ℝ} (hd : 0 < d) (hK : 0 < K) :
    ∃ c > 0, ∀ {G : ℝ → ℂ} {f : ℝ → ℝ}, Integrable (fun x => f x/x^2) → (∀ x, 0 ≤ f x) →
      ∀ {u : ℝ}, 0 < |u| → 0 < ‖G u‖ → ‖G u‖ < ρ/4 →
        (∀ x ∈ Icc u (u+|u|/2), f x = v.value (G x) ∧
          dist (G x) (G u)^2 ≤ K*((x-u)/|u|)*‖G u‖^2) →
        d*‖G u‖^2 ≤ v.value (G u) → c*‖G u‖^2/|u| ≤ traceMoment f := by
  obtain ⟨c,hc,Q⟩ := large_boundary_value_uniform hd hK
  exact ⟨c,hc,Q he hρ hr heρ hk hk' v hb H⟩

end Muskat.Proof
