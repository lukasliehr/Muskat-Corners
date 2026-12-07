module

public import Muskat.Two.AngularPolynomial

@[expose] public section

/-! # Recovery of the conjugate and the full finite homogeneous expansion -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology Interval

namespace Muskat.Two.AngularCone
open AngularRadial

variable (C : AngularCone)

theorem theta_range : Set.range (fun x : I => C.theta x) = Icc (-C.lowerAngle) (2*π-C.lowerAngle) := by
  ext θ;constructor
  · rintro ⟨x,rfl⟩
    constructor <;> dsimp [theta] <;> nlinarith only [mul_le_mul_of_nonneg_left x.2.1 Real.two_pi_pos.le,
      mul_le_mul_of_nonneg_left x.2.2 Real.two_pi_pos.le]
  · intro h
    let x := (θ+C.lowerAngle)/(2*π)
    have h₀ : 0 ≤ x := div_nonneg (by linarith [h.1]) Real.two_pi_pos.le
    have h₁ : x ≤ 1 := (div_le_one Real.two_pi_pos).mpr (by linarith [h.2])
    refine ⟨⟨x,h₀,h₁⟩,?_⟩
    change -C.lowerAngle+2*π*((θ+C.lowerAngle)/(2*π))=θ
    field_simp [Real.pi_ne_zero];ring

namespace LogSolution
variable {C} (S : C.LogSolution)

theorem analytic_term (d c : ℝ) (A : ℂ) : Differentiable ℂ (fun z : ℂ => (c:ℂ)*A*Complex.exp ((d:ℂ)*z)) := by
  fun_prop

theorem exp_split (d t θ : ℝ) :
    Complex.exp ((d:ℂ)*logPoint t θ) = (Real.exp (d*t):ℂ)*unitPhase (d*θ) := by
  rw [Complex.ofReal_exp,unitPhase,← Complex.exp_add]
  congr 1;simp [logPoint];ring

theorem analytic_term_at (m c k t θ : ℝ) (A : ℂ) :
    stretch m ((c:ℂ)*A*Complex.exp ((k:ℂ)*logPoint t θ)) =
      (Real.exp (k*t)*c) • arc m k A θ := by
  rw [exp_split,arc,← stretch_real_smul];congr 1
  simp [Complex.real_smul];ring

theorem on_closed_strip (l r : ℝ) (hlr : l<r) (m : ℝ) (hm : m ≠ 0) (A : C.Index → ℂ)
    (hd : DifferentiableOn ℂ (fun z => stretch m⁻¹ (S.value z)) {z|z.im ∈ Ioo l r})
    (hl : Icc l r ⊆ Icc (-C.lowerAngle) (2*π-C.lowerAngle))
    (hval : ∀ i θ, θ ∈ Icc l r → (C.transfer i).value θ=arc m (C.frequency i) (A i) θ)
    (t θ : ℝ) (hθ : θ ∈ Icc l r) :
    S.value (logPoint t θ) =
      ∑ i ∈ (C.finite_frequencies S.power).toFinset,
        (Real.exp (C.frequency i*t)*S.coefficient i) • (C.transfer i).value θ := by
  classical
  let s := (C.finite_frequencies S.power).toFinset
  let E (z : ℂ) := ∑ i ∈ s, (S.coefficient i:ℂ)*A i*Complex.exp ((C.frequency i:ℂ)*z)
  let U := {z : ℂ | z.im ∈ Ioo l r}
  let G (z : ℂ) := stretch m⁻¹ (S.value z)-E z
  have ed : Differentiable ℂ E := fun z => DifferentiableAt.fun_sum (fun i _ => analytic_term _ _ _ z)
  have hc : Continuous G := ((stretch_continuous _).comp S.continuous).sub ed.continuous
  have hu : IsOpen U := isOpen_Ioo.preimage Complex.continuous_im
  have hex (t θ : ℝ) (hθ : θ ∈ Icc l r) :
      stretch m (E (logPoint t θ)) = ∑ i ∈ s,(Real.exp (C.frequency i*t)*S.coefficient i) • (C.transfer i).value θ := by
    let L : ℂ →ₗ[ℝ] ℂ := ⟨⟨stretch m,stretch_add m⟩,fun q z => stretch_real_smul m q z⟩
    change L (∑ i ∈ s,_) = _
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hi;rw [hval i θ hθ];exact analytic_term_at .. 
  have hr (z : ℂ) (hz : z ∈ U) : (G z).re=0 := by
    have hh := hl (show z.im ∈ Icc l r from ⟨hz.1.le,hz.2.le⟩)
    rw [← C.theta_range] at hh
    obtain ⟨x,hx⟩ := hh
    have he := congrArg Complex.re (hex z.re z.im ⟨hz.1.le,hz.2.le⟩)
    have hh' := S.finite_stream z.re x
    change (S.value (logPoint z.re (C.theta x))).re = _ at hh'
    simp only [streamFactor,ContinuousMap.coe_mk,hx] at hh'
    have hlog : logPoint z.re z.im=z := by apply Complex.ext <;> simp
    rw [hlog] at hh' he
    change (S.value z).re-(E z).re=0
    simp only [map_sum,Complex.re_sum,Complex.smul_re,smul_eq_mul] at he
    exact sub_eq_zero.mpr (hh'.trans he.symm)
  obtain ⟨w,hw⟩ := (hd.sub ed.differentiableOn).analyticOnNhd hu |>.eq_const_of_re_eq_const hr hu
    (((convex_Ioo (𝕜:=ℝ) l r).linear_preimage Complex.imLm).isConnected ⟨logPoint 0 ((l+r)/2),by
      change (logPoint 0 ((l+r)/2)).im ∈ Ioo l r;rw [logPoint_im];constructor <;> linarith⟩)
  have hw₀ : w=0 := by
    let θ₀ := (l+r)/2
    have hz : ∀ t, logPoint t θ₀ ∈ U := by intro t;change (logPoint t θ₀).im ∈ Ioo l r;rw [logPoint_im];dsimp [θ₀];constructor <;> linarith
    have hV : Tendsto (fun t => stretch m⁻¹ (S.value (logPoint t θ₀))) atBot (𝓝 0) := by
      simpa only [Function.comp_def,stretch_zero] using (stretch_continuous m⁻¹).continuousAt.tendsto.comp (S.at_vertex θ₀)
    have hE : Tendsto (fun t => E (logPoint t θ₀)) atBot (𝓝 0) := by
      have hh (i : C.Index) : Tendsto (fun t => (S.coefficient i:ℂ)*A i*Complex.exp ((C.frequency i:ℂ)*logPoint t θ₀)) atBot (𝓝 0) := by
        simp_rw [exp_split]
        have HE := Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.tendsto_exp_atBot.comp
          ((tendsto_const_mul_atBot_of_pos (C.frequency_pos i)).mpr tendsto_id))
        simpa using (HE.mul_const (unitPhase (C.frequency i*θ₀))).const_mul ((S.coefficient i:ℂ)*A i)
      simpa [E] using tendsto_finsetSum s (fun i _ => hh i)
    exact tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds (by simpa using hV.sub hE) (.of_forall fun t => (hw _ (hz t)).symm)
  have hclosed : EqOn G (fun _ => 0) (closure U) := (show EqOn G (fun _ => 0) U from fun z hz => (hw z hz).trans hw₀).closure hc continuous_const
  have hcU : closure U = {z : ℂ | z.im ∈ Icc l r} := by
    change closure (Complex.im ⁻¹' Ioo l r)=Complex.im ⁻¹' Icc l r
    rw [← closure_Ioo hlr.ne]
    exact (Complex.isOpenMap_im.preimage_closure_eq_closure_preimage Complex.continuous_im _).symm
  have hz := hclosed (show logPoint t θ ∈ closure U by rw [hcU];simpa)
  change stretch m⁻¹ (S.value (logPoint t θ))-E (logPoint t θ)=0 at hz
  have hfinal := congrArg (stretch m) (sub_eq_zero.mp hz)
  rw [stretch_comp,mul_inv_cancel₀ hm,stretch_one,hex t θ hθ] at hfinal;exact hfinal

/-- Exact finite vector expansion, valid up to and across both conductivity jumps. -/
theorem finite_expansion (t θ : ℝ) (hθ : θ ∈ Icc (-C.lowerAngle) (2*π-C.lowerAngle)) :
    S.value (logPoint t θ) = ∑ i ∈ (C.finite_frequencies S.power).toFinset,
        (Real.exp (C.frequency i*t)*S.coefficient i) • (C.transfer i).value θ := by
  rcases le_total θ C.lowerAngle with h|h
  · exact S.on_closed_strip _ _ (by linarith [C.angle_pos]) _ C.lower_pos.ne' _ S.differentiable_left
      (Icc_subset_Icc_right (by linarith [C.angle_lt,Real.pi_pos])) (fun i _ h => (C.transfer i).value_left h.2) t θ ⟨hθ.1,h⟩
  · exact S.on_closed_strip _ _ (by linarith [C.angle_lt,Real.pi_pos]) _ C.upper_pos.ne' _ S.differentiable_right
      (Icc_subset_Icc_left (by linarith [C.angle_pos])) (fun i _ h => (C.transfer i).value_right h.1) t θ ⟨h,hθ.2⟩

end LogSolution
end Muskat.Two.AngularCone
