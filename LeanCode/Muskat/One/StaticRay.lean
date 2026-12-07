module

public import Muskat.One.StaticToFlow
public import Muskat.One.ScalePrimitive
public import Muskat.One.PinQuadraticBarrier
public import Muskat.One.PinnedFlux

@[expose] public section

/-! # From the pin-uniform trace moment to static contact -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof

theorem poisson_ray_le_moment {f : ℝ → ℝ} (hf : Measurable f) (hn : ∀ u, 0 ≤ f u) (hJ : Integrable (fun u => f u/u^2))
    {y : ℝ} (hy : 0 < y) : halfPoisson f (-(y:ℂ)*Complex.I) ≤ y/π * traceMoment f := by
  rw [show -(y:ℂ)*Complex.I=(⟨0,-y⟩:ℂ) by apply Complex.ext <;> simp, halfPoisson_formula _ _ hy]
  simp only [sub_zero]
  have hpt : ∀ᵐ u : ℝ, f u*y/(u^2+y^2) ≤ y*(f u/u^2) := by
    filter_upwards [volume.ae_ne (0:ℝ)] with u hu
    calc
      _ = y*(f u/(u^2+y^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (hn u) (sq_pos_of_ne_zero hu)
        (le_add_of_nonneg_right (sq_nonneg y))) hy.le
  have hi : Integrable (fun u : ℝ => f u*y/(u^2+y^2)) := (hJ.const_mul y).mono'
    (by exact ((hf.mul measurable_const).div ((measurable_id.pow_const 2).add measurable_const)).aestronglyMeasurable)
    (hpt.mono fun u hu => by
      change ‖f u*y/(u^2+y^2)‖ ≤ _
      rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg (mul_nonneg (hn u) hy.le) (add_nonneg (sq_nonneg u) (sq_nonneg y)))]
      exact hu)
  have H := integral_mono_ae hi (hJ.const_mul y) hpt
  rw [integral_const_mul] at H
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ π⁻¹)).trans_eq (by unfold traceMoment; ring)

/-- A bound for the trace moment uniform over the positive pin radii
implies the linear bound for the unpinned obstacle on the same ray. -/
theorem static_ray_of_pin_trace {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)
    (hg : Continuous g) (hbij : BijOn C.F {z : ℂ | z.im < 0} (below g))
    {a y s M : ℝ} (ha : 0 < a) (hy : 0 < y) (hs : 0 ≤ s)
    (hsize : ∀ z ∈ lowerCap a, ‖C.scaledMap y z‖ < (1/16:ℝ)/4) :
    let b := capSource (capCompletion (C.scaledFluid y) (2*(1/16)))
      (capCompletion_open (C.scaledFluid_open hg y) _).measurableSet
    (∀ e ∈ Ioo 0 ((1/16:ℝ)/4), ∀ v : DiskObstacle e s b, traceMoment (C.cutoffTrace ha y v.value) ≤ M*s) →
    ∃ V : DiskObstacle (-1) s b, V.value 0 = 0 ∧
      ∀ q ∈ Ioc 0 (a/8), V.value (C.scaledMap y (-(q:ℂ)*Complex.I)) ≤ (M/π+2/a)*s*q := by
  intro b hJ
  let G := C.scaledMap y
  have cG := C.scaledMap_continuous y
  have G₀ : G 0 = 0 := by simp [G,CornerChart.scaledMap]
  have bB := capSource_range (capCompletion (C.scaledFluid y) (2*(1/16))) (capCompletion_open (C.scaledFluid_open hg y) _).measurableSet
  obtain ⟨V⟩ := exists_diskObstacle (e := -1) (Or.inl (by norm_num)) (by norm_num) hs b bB
  have ray (q : ℝ) (hq : q ∈ Ioc 0 (a/8)) : V.value (G (-(q:ℂ)*Complex.I)) ≤ (M/π+2/a)*s*q := by
    let z := G (-(q:ℂ)*Complex.I)
    have hqn : ‖-(q:ℂ)*Complex.I‖=q := by simp [abs_of_pos hq.1]
    have hz : 0 < ‖z‖ := by
      apply norm_pos_iff.mpr
      dsimp [z,G,CornerChart.scaledMap]
      apply div_ne_zero (sub_ne_zero.mpr (C.F.injective.ne ?_)) (Complex.ofReal_ne_zero.mpr (C.rayRadius_positive hy).ne')
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne') (norm_pos_iff.mp (hqn.trans_gt hq.1))
    have hzR : ‖z‖ < 5/2 := (hsize _ ⟨mem_closedBall_zero_iff.mpr (hqn.trans_le (by linarith [hq.2] : q ≤ 4*a)),
      by simp [hq.1.le]⟩).trans (by norm_num)
    have H (e : ℝ) (he : e ∈ Ioo 0 ((1/16:ℝ)/4)) (hez : e < ‖z‖) :
        V.value z ≤ (M/π+2/a)*s*q + pinLog e s z := by
      obtain ⟨v⟩ := exists_diskObstacle (e := e) (Or.inr he.1) (by linarith [he.2]) hs b bB
      have model := pin_halfDisk_majorant (C.scaledFluid_open hg y) (ρ := 1/16) (by norm_num) (by norm_num)
        he.1 (by linarith [he.2]) ha cG (C.scaledMap_analytic hy) (fun _ hz => C.scaledMap_into_graph hbij hy hz)
        (fun z hz hzn => hsize z ⟨mem_closedBall_zero_iff.mpr hzn,hz⟩) v
        (by simp [hq.1] : (-(q:ℂ)*Complex.I).im < 0) (hqn.trans_lt (by linarith [hq.2] : q < a/4))
      let f := C.cutoffTrace ha y v.value
      have hfi := pinTrace_integrable he.1 (by linarith [he.2]) ha (G := fun u => G (u:ℂ)) v
        (cG.comp Complex.continuous_ofReal) (by simpa using G₀)
      have hfm : Measurable f := (traceCutoff a ha).continuous.measurable.mul
        (v.continuous.comp (cG.comp Complex.continuous_ofReal)).measurable
      have hP := poisson_ray_le_moment hfm (fun u => mul_nonneg (traceCutoff a ha).nonneg (v.bounds _).1) hfi hq.1
      change v.value z ≤ halfPoisson f _+_ at model
      simp only [Complex.mul_I_im,Complex.neg_re,Complex.ofReal_re,neg_neg] at model
      have htrace : traceMoment f ≤ M*s := hJ e he v
      have hu := (v.remove_pin he.1 (by linarith [he.2]) hs V (z := z) ⟨hez,hzR⟩).2
      nlinarith only [hu,model,hP,mul_le_mul_of_nonneg_left htrace (div_nonneg hq.1.le pi_pos.le),
        show q/π*(M*s)+(2*s/a)*q = (M/π+2/a)*s*q by ring]
    have hl := (pinLog_tendsto_zero s z).const_add ((M/π+2/a)*s*q)
    apply le_of_tendsto_of_tendsto tendsto_const_nhds (by simpa only [add_zero] using hl)
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hz),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<(1/16)/4))] with e h₁ h₂ h₃
    exact H e ⟨h₁,h₃⟩ h₂
  refine ⟨V,le_antisymm ?_ (V.bounds 0).1,ray⟩
  let Z (q : ℝ) := G (-(q:ℂ)*Complex.I)
  have hc : Continuous (fun q : ℝ => V.value (Z q)) := V.continuous.comp
    (cG.comp (Complex.continuous_ofReal.neg.mul continuous_const))
  have hl : Tendsto (fun q : ℝ => V.value (Z q)) (𝓝[>] 0) (𝓝 (V.value 0)) := by
    simpa [Z,G₀] using (hc.continuousAt (x := (0:ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hR : Tendsto (fun q : ℝ => (M/π+2/a)*s*q) (𝓝[>] 0) (𝓝 0) := by
    have H : ContinuousAt (fun q : ℝ => (M/π+2/a)*s*q) 0 := by fun_prop
    simpa using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine le_of_tendsto_of_tendsto hl hR ?_
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by positivity : 0<a/8))] with q h₁ h₂
  exact ray q ⟨h₁,le_of_lt (show q<a/8 from h₂)⟩

end Muskat.Proof
