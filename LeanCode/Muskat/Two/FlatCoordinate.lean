module

public import Muskat.Two.EnergyTime

@[expose] public section

/-! Identification of a flat transmission coordinate from its constant
stream gradient, including both closed half-planes and their interface. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace Complex
open scoped Topology ContDiff

namespace Muskat.Two

def flatCoordinate (b l h : ℝ) (z : ℂ) : ℂ := ⟨b*z.re,b*flatConductivity l h z*z.im⟩

theorem continuous_flatCoordinate (b l h : ℝ) : Continuous (flatCoordinate b l h) := by
  let f (z : ℂ) := b*l*z.im
  let g (z : ℂ) := b*h*z.im
  have hc : Continuous (fun z : ℂ => if z.im ≤ 0 then f z else g z) := by
    apply Continuous.if_le (continuous_const.mul Complex.continuous_im) (continuous_const.mul Complex.continuous_im)
      Complex.continuous_im continuous_const
    intro z hz; change b*l*z.im = b*h*z.im; rw [show z.im = 0 from hz]; simp
  have he (z : ℂ) : (if z.im ≤ 0 then f z else g z) = b*flatConductivity l h z*z.im := by
    rcases lt_trichotomy z.im 0 with hz|hz|hz
    · simp [f,g,flatConductivity,hz,hz.le]
    · simp [f,g,flatConductivity,hz]
    · simp [f,g,flatConductivity,hz.not_ge,hz.not_gt]
  have hh : Continuous (fun z : ℂ => b*flatConductivity l h z*z.im) := by simpa only [he] using hc
  exact Complex.equivRealProdCLM.symm.continuous.comp (((continuous_const (y := b)).mul Complex.continuous_re).prodMk hh)

theorem constant_horizontal_gradient (b : ℝ) : WeakSpatialGradient (fun z : ℂ => b*z.re) (horizontalField b) := by
  have hh : WeakSpatialGradient (fun _ : ℂ => (0:ℝ)) (fun _ : ℂ => (0:ℂ)) := by
    exact ⟨fun _ _ => ⟨MemLp.zero,MemLp.zero⟩,fun φ _ => by simp⟩
  unfold horizontalField; simpa only [add_zero] using hh.add_horizontal b

theorem flatCoordinate_unique {u v : ℂ → ℝ} {D : ℂ → ℂ} {b l h : ℝ} (hl : 0 < l) (hh : 0 < h)
    (hu : Continuous u) (hv : Continuous v) (hw : WeakSpatialGradient u D)
    (hc : WeakSpatialGradient v (conjugateGradient (flatConductivity l h) D))
    (hD : D =ᵐ[volume] horizontalField b) (h0 : u 0 = 0 ∧ v 0 = 0) :
    ∀ z, (⟨u z,v z⟩ : ℂ) = flatCoordinate b l h z := by
  have hue : u = fun z : ℂ => b*z.re := eq_of_ae_gradient hu (continuous_const.mul Complex.continuous_re)
    hw (constant_horizontal_gradient b) hD (by simpa only [Complex.zero_re,mul_zero] using h0.1)
  have he {k : ℝ} {U : Set ℂ} (hk : k ≠ 0) (ho : IsOpen U) (hu' : IsConnected U)
      (hm : ∀ z ∈ U,flatConductivity l h z = k) (hin : 0 ∈ closure U) :
      ∀ z ∈ closure U, v z = b*k*z.im := by
    let F (z : ℂ) := (⟨u z,v z/k⟩ : ℂ) - (b:ℂ)*z
    have ha : AnalyticOnNhd ℂ F U := (analytic_constant_phase hu hv hw hc ho hk hm).sub (analyticOnNhd_const.mul analyticOnNhd_id)
    have hF : Continuous F := (Complex.equivRealProdCLM.symm.continuous.comp (hu.prodMk (hv.div_const k))).sub
      (continuous_const.mul continuous_id)
    obtain ⟨a,ha⟩ := ha.eq_const_of_re_eq_const (c₀ := 0) (fun z _ => by simp [F,hue,Complex.mul_re]) ho hu'
    have hEq : EqOn F (fun _ => a) (closure U) := (show EqOn F (fun _ => a) U from fun z hz => ha z hz).closure hF continuous_const
    have h0F : F 0 = 0 := by apply Complex.ext <;> simp [F,h0.1,h0.2]
    have hca : a = 0 := (hEq hin).symm.trans h0F
    intro z hz
    have H := congrArg Complex.im ((hEq hz).trans hca)
    simp only [F,Complex.sub_im,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,Complex.zero_im,
      sub_eq_zero] at H
    exact ((div_eq_iff hk).mp H).trans (by ring)
  let L := Complex.im ⁻¹' Iio (0:ℝ)
  let U := Complex.im ⁻¹' Ioi (0:ℝ)
  have clL : closure L = Complex.im ⁻¹' Iic 0 := by
    rw [← closure_Iio (a := (0:ℝ))]; exact (Complex.isOpenMap_im.preimage_closure_eq_closure_preimage Complex.continuous_im _).symm
  have clU : closure U = Complex.im ⁻¹' Ici 0 := by
    rw [← closure_Ioi (a := (0:ℝ))]; exact (Complex.isOpenMap_im.preimage_closure_eq_closure_preimage Complex.continuous_im _).symm
  have coL : IsConnected L := ((convex_Iio (𝕜 := ℝ) (0:ℝ)).linear_preimage Complex.imLm).isConnected ⟨-Complex.I,by simp⟩
  have coU : IsConnected U := ((convex_Ioi (𝕜 := ℝ) (0:ℝ)).linear_preimage Complex.imLm).isConnected ⟨Complex.I,by simp⟩
  intro z
  apply Complex.ext (congrFun hue z)
  by_cases hz : z.im < 0
  · have H := he hl.ne' (isOpen_Iio.preimage Complex.continuous_im) coL (fun z hz => if_pos hz) (by rw [clL]; simp)
    exact (H z (subset_closure hz)).trans (by simp [flatCoordinate,flatConductivity,hz])
  · have H := he hh.ne' (isOpen_Ioi.preimage Complex.continuous_im) coU (fun z hz => if_neg (show 0 < z.im from hz).not_gt)
      (by rw [clU]; simp)
    exact (H z (by rw [clU]; exact (show 0 ≤ z.im from le_of_not_gt hz))).trans (by simp [flatCoordinate,flatConductivity,hz])

end Muskat.Two
