module

public import Muskat.One.FlankRegularity
public import Muskat.One.InteriorDistortion

@[expose] public section

/-! # Local Lipschitz bounds for a conformal chart on the smooth flanks -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof

/-- A local derivative bound up to the open half-plane yields a Lipschitz
bound on a smaller closed half-disk by continuity up to the diameter. -/
theorem lipschitz_lowerCap {F : ℂ → ℂ} (cf : Continuous F)
    (hf : DifferentiableOn ℂ F {z : ℂ | z.im < 0}) {x d T M : ℝ}
    (hd : 0 < d) (hT : 0 < T) (hM : 0 ≤ M)
    (hb : ∀ {u t : ℝ}, |u-x| ≤ d → 0 < t → t ≤ T → ‖deriv F (⟨u,-t⟩ : ℂ)‖ ≤ M) :
    ∃ r > 0, LipschitzOnWith ⟨M,hM⟩ F (ball (x:ℂ) r ∩ {z | z.im ≤ 0}) := by
  let r := min d T
  have hr : 0 < r := lt_min hd hT
  let H := {z : ℂ | z.im < 0}
  let U := ball (x:ℂ) r ∩ H
  have hcv : Convex ℝ U := (convex_ball _ _).inter ((convex_Iio (0:ℝ)).linear_preimage Complex.imLm)
  have hopen : IsOpen H := isOpen_lt Complex.continuous_im continuous_const
  have hlip : LipschitzOnWith ⟨M,hM⟩ F U := hcv.lipschitzOnWith_of_nnnorm_fderiv_le
    (𝕜 := ℂ) (fun z hz => (hf z hz.2).differentiableAt (hopen.mem_nhds hz.2)) (by
      intro z hz
      change ‖fderiv ℂ F z‖ ≤ M
      rw [← norm_deriv_eq_norm_fderiv]
      have h := mem_ball_iff_norm.mp hz.1
      have hre := (Complex.abs_re_le_norm (z-(x:ℂ))).trans h.le
      have him := (Complex.abs_im_le_norm (z-(x:ℂ))).trans h.le
      simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at hre him
      have HH := hb (hre.trans (min_le_left ..)) (neg_pos.mpr (show z.im < 0 from hz.2))
        ((neg_le_abs _).trans (him.trans (min_le_right ..)))
      simpa only [neg_neg] using HH)
  refine ⟨r,hr,(hlip.closure cf.continuousOn).mono ?_⟩
  intro z hz
  have hcl : z ∈ closure H := by
    change z ∈ closure (below (fun _ => 0))
    rw [closure_below continuous_const]
    exact hz.2
  exact isOpen_ball.inter_closure ⟨hz.1,hcl⟩

namespace CornerChart
variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem scaledMap_continuous (y : ℝ) : Continuous (C.scaledMap y) := by
  unfold scaledMap
  exact (((C.F.continuous.comp (continuous_const.mul continuous_id)).sub continuous_const).div_const _)

theorem scaledMap_analytic {y : ℝ} (hy : 0 < y) : AnalyticOnNhd ℂ (C.scaledMap y) {z : ℂ | z.im < 0} := by
  intro z hz
  have him : ((y:ℂ)*z).im < 0 := by simp [Complex.mul_im]; exact mul_neg_of_pos_of_neg hy hz
  exact (((C.analytic _ him).comp (show AnalyticAt ℂ (fun z : ℂ => (y:ℂ)*z) z by fun_prop)).sub analyticAt_const).div_const

theorem scaledMap_deriv {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z.im < 0) :
    deriv (C.scaledMap y) z = (y:ℂ)*deriv C.F ((y:ℂ)*z)/(C.rayRadius y : ℂ) := by
  have him : ((y:ℂ)*z).im < 0 := by simp [Complex.mul_im]; exact mul_neg_of_pos_of_neg hy hz
  have H := (((C.analytic _ him).differentiableAt.hasDerivAt.comp z
    ((hasDerivAt_id z).const_mul (y:ℂ))).sub_const (C.F 0)).div_const (C.rayRadius y:ℂ)
  unfold scaledMap
  simpa only [Function.comp_def,id_eq,mul_one,mul_comm (deriv C.F _)] using H.deriv

theorem scaledMap_lipschitz_flanks {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {y : ℝ}, 0 < y → ∀ {a : ℝ}, 0 < |a| → y*|a| ≤ r →
      ∃ δ > 0, ∃ K : ℝ≥0, LipschitzOnWith K (C.scaledMap y) (ball (a:ℂ) δ ∩ {z | z.im ≤ 0}) := by
  obtain ⟨r,hr,H⟩ := C.smooth_flank_bounds hg hs
  refine ⟨r,hr,?_⟩
  intro y hy a ha har
  have hya : |y*a| = y*|a| := by rw [abs_mul,abs_of_pos hy]
  obtain ⟨d,hd,T,hT,M,hM,hbound⟩ := H (hya ▸ mul_pos hy ha) (hya ▸ har)
  let A := y*M/C.rayRadius y
  have hR : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have hA : 0 ≤ A := div_nonneg (mul_nonneg hy.le hM.le) hR.le
  obtain ⟨δ,hδ,hlip⟩ := lipschitz_lowerCap (C.scaledMap_continuous y) (C.scaledMap_analytic hy).differentiableOn
    (x := a) (div_pos hd hy) (div_pos hT hy) hA (by
      intro u t hu ht htT
      have hh := hbound (x := y*u) (t := y*t) (by
        rw [← mul_sub,abs_mul,abs_of_pos hy,mul_comm]
        exact (le_div_iff₀ hy).mp hu) (mul_pos hy ht) (by linarith [(le_div_iff₀ hy).mp htT])
      rw [C.scaledMap_deriv hy (neg_lt_zero.mpr ht),norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
        Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
      have he : (y:ℂ)*(⟨u,-t⟩:ℂ) = ⟨y*u,-(y*t)⟩ := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
      rw [he]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh.2 hy.le) hR.le)
  exact ⟨δ,hδ,_,hlip⟩

end CornerChart
end Muskat.Proof
