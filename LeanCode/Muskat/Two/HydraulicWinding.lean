module

public import Muskat.Two.JacobianPositive
public import Muskat.Analysis.WindingIntegral

@[expose] public section

/-! Degree one of each sufficiently large image circle about every
prescribed target. A single round reference circle, scaled to dominate
both conductivities, works for both signs of the hydraulic slope. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem diagonal_norm_le {p q C : ℝ} (hp : |p| ≤ C) (hq : |q| ≤ C) (z : ℂ) :
    ‖(⟨p*z.re,q*z.im⟩ : ℂ)‖ ≤ C*‖z‖ := by
  have hc := (abs_nonneg p).trans hp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  have hp' := mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hc).mpr hp) (sq_nonneg z.re)
  have hq' := mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg _) hc).mpr hq) (sq_nonneg z.im)
  simp only [sq_abs] at hp' hq'
  rw [Complex.sq_norm,mul_pow,Complex.sq_norm]
  simp only [Complex.normSq_apply]
  nlinarith

theorem flatCoordinate_round_comparison {b l h : ℝ} (hb : b ≠ 0) (hl : 0 < l) (hh : 0 < h) :
    ∃ B : ℝ, B ≠ 0 ∧ ∃ c : ℝ, 0 ≤ c ∧ c < |B| ∧
      ∀ z ∈ sphere (0:ℂ) 1, ‖flatCoordinate b l h z - B • z‖ ≤ c := by
  let A := max 1 (max l h)
  let C := max |1-A| (max |l-A| |h-A|)
  have hp : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  have hA (t : ℝ) (ht : 0 < t) (ht' : t ≤ A) : |t-A| < A := by rw [abs_of_nonpos (sub_nonpos.mpr ht')]; linarith
  have hc : 0 ≤ C := (abs_nonneg _).trans (le_max_left ..)
  have hca : C < A := max_lt (hA 1 zero_lt_one (le_max_left ..)) (max_lt (hA l hl ((le_max_left ..).trans (le_max_right ..)))
    (hA h hh ((le_max_right ..).trans (le_max_right ..))))
  refine ⟨b*A,mul_ne_zero hb hp.ne',|b| * C,mul_nonneg (abs_nonneg _) hc,?_,?_⟩
  · rw [abs_mul,abs_of_pos hp]; exact mul_lt_mul_of_pos_left hca (abs_pos.mpr hb)
  intro z hz
  let k := flatConductivity l h z
  have hk : |k-A| ≤ C := by
    unfold k flatConductivity; split
    · exact (le_max_left ..).trans (le_max_right ..)
    · exact (le_max_right ..).trans (le_max_right ..)
  have he : flatCoordinate b l h z - (b*A) • z = b • (⟨(1-A)*z.re,(k-A)*z.im⟩ : ℂ) := by
    apply Complex.ext <;> simp only [flatCoordinate,Complex.sub_re,Complex.sub_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,k] <;> ring
  have hn : ‖z‖ = 1 := by simpa only [mem_sphere,dist_zero_right] using hz
  rw [he,norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((diagonal_norm_le (le_max_left ..) hk z).trans_eq (by rw [hn,mul_one])) (abs_nonneg _)

theorem shifted_unit_angle (s : ℝ) :
    Complex.exp (((2*Real.pi*s-Real.pi:ℝ):ℂ)*Complex.I) = -Complex.exp (((2*Real.pi*s:ℝ):ℂ)*Complex.I) := by
  rw [Complex.ofReal_sub,sub_mul,Complex.exp_sub,Complex.exp_pi_mul_I,div_neg,div_one]

def imageDiskBoundary (F : ℂ → ℂ) (hF : Continuous F) (z : ℂ) (r : ℝ) : C(unitInterval,ℂ) :=
  unitCurve (fun s : ℝ => F (circleMap z r (2*Real.pi*s-Real.pi))) (hF.comp (by unfold circleMap; fun_prop))

theorem winding_shifted (γ : C(unitInterval,ℂ)) (q : ℂ) :
    windingNumber (shiftedCurve γ q) 0 = windingNumber γ q := by
  have he : shiftedCurve (shiftedCurve γ q) 0 = shiftedCurve γ q := by ext; simp [shiftedCurve]
  classical
  let W (v : C(unitInterval,ℂ)) : ℤ := if h : ∃ m : ℤ, ∀ L : C(unitInterval,ℂ), IsLogLiftOf L v → L 1-L 0 = 2*Real.pi*Complex.I*m then h.choose else 0
  exact congrArg W he

/-- Every large counterclockwise image circle has winding one about q. -/
theorem hydraulicWinding {I : Set ℝ} {S : TwoFluid I} (hμ : S.μLower ≠ S.μUpper) {t : I} (H : HydraulicState S t) (q : ℂ) :
    ∀ᶠ R : ℝ in atTop, windingNumber (imageDiskBoundary H.point H.point_continuous 0 R) q = 1 := by
  let K := sphere (0:ℂ) 1
  let F := flatCoordinate (hydraulicSlope S) S.μLower S.μUpper
  obtain ⟨B,hB,c,hc,hcB,hflat⟩ := flatCoordinate_round_comparison (hydraulicSlope_ne_zero S hμ) S.viscosities.1 S.viscosities.2
  let ε := (|B|-c)/3
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hu := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp (asymptoticCoordinate H) K (isCompact_sphere ..)) ε hε
  have hq : Tendsto (fun r : ℝ => ‖q‖/r) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [hu,hq.eventually_lt_const hε,eventually_gt_atTop (0:ℝ)] with R hR hqR hRp
  let C₀ := (R*B:ℝ)
  let y (s : unitInterval) := Complex.exp (((2*Real.pi*(s:ℝ)-Real.pi:ℝ):ℂ)*Complex.I)
  let γ : C(unitInterval,ℂ) := ⟨fun s => (C₀:ℂ)*y s,by dsimp only [y]; fun_prop⟩
  let Γ := imageDiskBoundary H.point H.point_continuous 0 R
  let δ := shiftedCurve Γ q
  have hγ : γ 0 = γ 1 := by simp only [γ,y,ContinuousMap.coe_mk,shifted_unit_angle]; simp [Complex.exp_two_pi_mul_I]
  have hδ : δ 0 = δ 1 := by simp only [δ,Γ,shiftedCurve,imageDiskBoundary,unitCurve,circleMap,ContinuousMap.sub_apply,ContinuousMap.const_apply,ContinuousMap.coe_mk,shifted_unit_angle]; simp [Complex.exp_two_pi_mul_I]
  have hcomp (s : unitInterval) : ‖δ s-γ s‖ < ‖γ s-0‖ := by
    let x := y s
    have hn : ‖x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have hx : x ∈ K := by simpa only [K,mem_sphere,dist_zero_right] using hn
    have had := hR x hx
    change dist (F x) (R⁻¹ • H.point (zoom 0 R x)) < ε at had
    have he (r : ℝ) : circleMap (0:ℂ) r (2*Real.pi*(s:ℝ)-Real.pi) = r • x := by simp [circleMap,x,y,Complex.real_smul]
    have hΓ : Γ s = H.point (R • x) := congrArg H.point (he R)
    have hγs : γ s = R • (B • x) := by change ((R*B:ℝ):ℂ)*x = _; simp [Complex.real_smul,mul_assoc]
    have hf := hflat x hx
    change ‖F x - B • x‖ ≤ c at hf
    have hsplit : ‖R⁻¹ • H.point (R • x)-B • x‖ ≤ ε+c := by
      have hh := dist_triangle (R⁻¹ • H.point (R • x)) (F x) (B • x)
      rw [dist_comm] at had
      simp only [zoom,zero_add,dist_eq_norm] at had hh
      linarith
    have hmult := mul_le_mul_of_nonneg_left hsplit hRp.le
    have hmulnorm (w : ℂ) : R*‖w‖ = ‖R • w‖ := by rw [norm_smul,Real.norm_of_nonneg hRp.le]
    rw [hmulnorm] at hmult
    have hscale : R • (R⁻¹ • H.point (R • x)-B • x) = H.point (R • x)-R • (B • x) := by simp [smul_sub,hRp.ne']
    rw [hscale] at hmult
    change ‖Γ s - q - γ s‖ < ‖γ s-0‖
    rw [hΓ,hγs,sub_zero,norm_smul,norm_smul,hn,mul_one,Real.norm_eq_abs,abs_of_pos hRp,Real.norm_eq_abs]
    have ht := norm_sub_le (H.point (R • x)-R • (B • x)) q
    rw [show H.point (R • x)-q-R • (B • x) = H.point (R • x)-R • (B • x)-q by abel]
    have hsmall := (div_lt_iff₀ hRp).mp hqR
    have hgap : 2*ε+c < |B| := by dsimp only [ε]; linarith
    nlinarith [mul_lt_mul_of_pos_left hgap hRp]
  have ht := windingNumber_eq_of_dist_lt hγ hδ hcomp
  have hunit := winding_scaled_circle (-(C₀:ℂ)) (neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (mul_ne_zero hRp.ne' hB)))
  let γ₀ : C(unitInterval,ℂ) := ⟨fun s => -(C₀:ℂ)*Complex.exp (((2*Real.pi*(s:ℝ):ℝ):ℂ)*Complex.I),by fun_prop⟩
  have heγ : γ = γ₀ := by
    apply ContinuousMap.ext; intro s
    change (C₀:ℂ)*Complex.exp _ = -(C₀:ℂ)*Complex.exp _
    rw [shifted_unit_angle]; ring
  change windingNumber γ₀ 0 = 1 at hunit
  rw [← heγ] at hunit
  exact (winding_shifted Γ q).symm.trans (ht.symm.trans hunit)

end Muskat.Two
