module

public import Muskat.Two.TraceLayer
public import Muskat.Analysis.SmoothRadialDegree
public import Muskat.Two.ScaleTransmission

@[expose] public section

/-! Logarithmic cutoffs of a planar point. Their radial Dirichlet masses
tend to zero, while each cutoff equals one in a neighborhood of its pole. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

/-- Smooth scalar profile as a function of squared distance. -/
def capacityProfile (N : ℝ) (s : ℝ) := if s ≤ 0 then 1 else Real.smoothTransition (-Real.log s/N)

theorem capacityProfile_one {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : s ≤ Real.exp (-N)) : capacityProfile N s = 1 := by
  by_cases hz : s ≤ 0
  · simp [capacityProfile,hz]
  · have hh := Real.log_le_log (lt_of_not_ge hz) hs
    rw [Real.log_exp] at hh
    simp only [capacityProfile,if_neg hz]
    exact Real.smoothTransition.one_of_one_le ((le_div_iff₀ hN).mpr (by linarith))

theorem capacityProfile_zero {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : 1 ≤ s) : capacityProfile N s = 0 := by
  simp only [capacityProfile,if_neg (zero_lt_one.trans_le hs).not_ge]
  exact Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Real.log_nonneg hs)) hN.le)

theorem capacityProfile_smooth {N : ℝ} (hN : 0 < N) : ContDiff ℝ ∞ (capacityProfile N) := by
  apply contDiff_iff_contDiffAt.mpr
  intro s
  by_cases hz : 0 < s
  · apply (Real.smoothTransition.contDiff.contDiffAt.comp s ((Real.contDiffAt_log.mpr hz.ne').neg.div_const N)).congr_of_eventuallyEq
    filter_upwards [eventually_gt_nhds hz] with y hy using if_neg hy.not_ge
  · apply (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq
    filter_upwards [eventually_lt_nhds ((le_of_not_gt hz).trans_lt (Real.exp_pos (-N)))] with y hy using capacityProfile_one hN hy.le

theorem capacityProfile_bounds (N s : ℝ) : 0 ≤ capacityProfile N s ∧ capacityProfile N s ≤ 1 := by
  unfold capacityProfile
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩

theorem capacityProfile_tendsto {s : ℝ} (hs : 0 < s) : Tendsto (fun n : ℕ => capacityProfile (n+1) s) atTop (𝓝 0) := by
  simp only [capacityProfile,if_neg hs.not_ge]
  have ht : Tendsto (fun n : ℕ => -Real.log s/(n+1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have he := (Real.smoothTransition.continuous.tendsto 0).comp ht
  simpa only [Real.smoothTransition.zero_of_nonpos le_rfl,Function.comp_def] using he

def capacityDensity (N s : ℝ) := 4*s*(deriv (capacityProfile N) s)^2

theorem capacityDensity_smooth {N : ℝ} (hN : 0 < N) : ContDiff ℝ ∞ (capacityDensity N) :=
  (contDiff_const.mul contDiff_id).mul ((contDiff_infty_iff_deriv.mp (capacityProfile_smooth hN)).2.pow 2)

theorem capacityDensity_small {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : s < Real.exp (-N)) :
    capacityDensity N s = 0 := by
  have he : capacityProfile N =ᶠ[𝓝 s] fun _ => 1 :=
    (eventually_lt_nhds hs).mono fun y hy => capacityProfile_one hN hy.le
  simp only [capacityDensity,he.deriv_eq,deriv_const,zero_pow (by decide : (2:ℕ)≠0),mul_zero]

theorem capacityDensity_outer {N : ℝ} (hN : 0 < N) {s : ℝ} (hs : 1 ≤ s) : capacityDensity N s = 0 := by
  have h (s : ℝ) (hs : 1 < s) : capacityDensity N s = 0 := by
    have he : capacityProfile N =ᶠ[𝓝 s] fun _ => 0 :=
      (eventually_gt_nhds hs).mono fun y hy => capacityProfile_zero hN hy.le
    simp only [capacityDensity,he.deriv_eq,deriv_const,zero_pow (by decide : (2:ℕ)≠0),mul_zero]
  have h' : EqOn (capacityDensity N) (fun _ => 0) (Ioi 1) := fun s hs => h s hs
  have he := h'.closure (capacityDensity_smooth hN).continuous continuous_const
  rw [closure_Ioi] at he
  exact he hs

theorem capacityDensity_near_zero {N : ℝ} (hN : 0 < N) : capacityDensity N =ᶠ[𝓝 0] fun _ => capacityDensity N 0 :=
  (eventually_lt_nhds (Real.exp_pos (-N))).mono fun _ hs => (capacityDensity_small hN hs).trans (capacityDensity_small hN (Real.exp_pos _)).symm

/-- The area integral of the squared radial gradient is at most C/N. -/
theorem capacityDensity_mass : ∃ C ≥ 0, ∀ N > 0, (∫ z : ℂ,capacityDensity N (‖z‖^2)) ≤ C/N := by
  obtain ⟨B,hB⟩ := transitionDensity_compact.exists_bound_of_continuous transitionDensity_continuous
  let C := 4*B^2*Real.pi
  refine ⟨C,by dsimp only [C]; positivity,?_⟩
  intro N hN
  let s := Real.exp (-N)
  have hs : 0 < s := Real.exp_pos _
  have hs₁ : s ≤ 1 := by simp only [s,Real.exp_le_one_iff,neg_nonpos]; exact hN.le
  let g := capacityDensity N
  have cg := (capacityDensity_smooth hN).continuous
  have hbound (x : ℝ) (hx : s ≤ x) : g x ≤ (4*B^2/N^2)*x⁻¹ := by
    have hp := hs.trans_le hx
    have dl := ((Real.hasDerivAt_log hp.ne').neg.div_const N)
    have hh := (((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide) _).hasDerivAt.comp x dl)
    have he : capacityProfile N =ᶠ[𝓝 x] Real.smoothTransition ∘ fun z => -Real.log z/N :=
      (eventually_gt_nhds hp).mono fun _ hz => if_neg hz.not_ge
    have hb := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hB (-Real.log x/N)))).mpr (hB (-Real.log x/N))
    simp only [sq_abs] at hb
    dsimp only [g,capacityDensity]
    simp only [Pi.neg_apply] at hh
    rw [he.deriv_eq,hh.deriv]
    change 4*x*(transitionDensity (-Real.log x/N)*(-x⁻¹/N))^2 ≤ _
    field_simp [hp.ne',hN.ne']; simpa only [neg_div] using hb
  have hZ : (∫ x in (0:ℝ)..s,g x)=0 := by
    rw [intervalIntegral.integral_of_le hs.le]
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    rcases hx.2.lt_or_eq with hh|rfl
    · exact capacityDensity_small hN hh
    · have he : EqOn g (fun _ => 0) (Iio s) := fun x hx => capacityDensity_small hN hx
      exact he.closure cg continuous_const (by rw [closure_Iio]; exact mem_Iic.mpr le_rfl)
  have hinv : ContinuousOn (fun x : ℝ => (4*B^2/N^2)*x⁻¹) (Icc s 1) :=
    continuousOn_const.mul (continuousOn_id.inv₀ (fun x hx => (hs.trans_le hx.1).ne'))
  have hmono := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hs₁ (cg.intervalIntegrable ..)
    (hinv.intervalIntegrable_of_Icc hs₁) (fun x hx => hbound x hx.1)
  have hL : Real.log (1/s) = N := by simp [one_div,s]
  rw [intervalIntegral.integral_const_mul,integral_inv_of_pos hs zero_lt_one,hL] at hmono
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := (volume : Measure ℝ)) (f := g) (a := (0:ℝ)) (b := s) (c := 1)
    (cg.intervalIntegrable ..) (cg.intervalIntegrable ..)
  rw [hZ,zero_add] at hadd
  rw [radial_test_mass cg (ρ := 1) zero_lt_one (by simpa only [one_pow] using (fun x hx => capacityDensity_outer hN hx : ∀ x ≥ 1, capacityDensity N x = 0)),one_pow,← hadd]
  exact (mul_le_mul_of_nonneg_left hmono Real.pi_pos.le).trans_eq (by dsimp only [C]; field_simp)

/-- A universal smooth annular cutoff for the target plane. Its scalar
argument is squared distance. It is zero up to the inner radius squared,
one beyond the outer radius squared, and has logarithmically small energy. -/
theorem annular_capacity_cutoff : ∃ A > 0, ∀ {l L : ℝ}, 0 < l → l < L →
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s ≤ l^2, θ s = 0) ∧ (∀ s ≥ L^2, θ s = 1) ∧
      (∀ s, 0 ≤ θ s ∧ θ s ≤ 1) ∧
      (∫ z : ℂ, 4*‖z‖^2 * (deriv θ (‖z‖^2))^2) ≤ A/Real.log (L/l) := by
  obtain ⟨C,hC,hbound⟩ := capacityDensity_mass
  refine ⟨C+1,by linarith,?_⟩
  intro l L hl hL
  have hp := hl.trans hL
  have hh : 0 < Real.log (L/l) := Real.log_pos ((one_lt_div hl).mpr hL)
  let N := 2*Real.log (L/l)
  have hN : 0 < N := by dsimp only [N]; positivity
  let θ (s : ℝ) := 1-capacityProfile N (s/L^2)
  have hscale : Real.exp (-N) = l^2/L^2 := by
    dsimp only [N]; rw [Real.exp_neg,two_mul,Real.exp_add,Real.exp_log (div_pos hp hl)]; field_simp
  have hθ : ContDiff ℝ ∞ θ := contDiff_const.sub ((capacityProfile_smooth hN).comp (contDiff_id.div_const _))
  refine ⟨θ,hθ,?_,?_,?_,?_⟩
  · intro s hs
    dsimp only [θ]; rw [capacityProfile_one hN (hscale ▸ div_le_div_of_nonneg_right hs (sq_nonneg _)),sub_self]
  · intro s hs
    dsimp only [θ]; rw [capacityProfile_zero hN ((one_le_div (sq_pos_of_pos hp)).mpr hs),sub_zero]
  · intro s
    obtain ⟨h,h'⟩ := capacityProfile_bounds N (s/L^2)
    dsimp only [θ]; constructor <;> linarith
  have hd (s : ℝ) : deriv θ s = -deriv (capacityProfile N) (s/L^2)/L^2 := by
    have H := ((((capacityProfile_smooth hN).differentiable (by simp) _).hasDerivAt.comp s
      ((hasDerivAt_id s).div_const (L^2))).const_sub 1).deriv
    convert! H using 1; simp [div_eq_mul_inv]
  have he (z : ℂ) : 4*‖z‖^2*(deriv θ (‖z‖^2))^2 = (L^2)⁻¹ * capacityDensity N (‖zoom 0 L⁻¹ z‖^2) := by
    rw [hd]; simp only [zoom,zero_add,norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos hp,mul_pow,capacityDensity]
    rw [show (L⁻¹)^2*‖z‖^2 = ‖z‖^2/L^2 by ring]
    ring
  simp only [he,integral_const_mul]
  rw [zoom_integral 0 (inv_pos.mpr hp) (fun z : ℂ => capacityDensity N (‖z‖^2))]
  have heq : (L^2)⁻¹*((L⁻¹)^2)⁻¹ = 1 := by field_simp
  rw [← mul_assoc,heq,one_mul]
  exact (hbound N hN).trans ((div_le_div_iff₀ hN hh).mpr (by dsimp only [N]; nlinarith [mul_nonneg hC hh.le]))

end Muskat.Two
