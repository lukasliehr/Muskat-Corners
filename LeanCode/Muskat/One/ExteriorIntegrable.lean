module

public import Muskat.One.ExteriorPoincare
public import Muskat.One.ExteriorCross
public import Muskat.Analysis.UnclippedGreen
public import Muskat.Analysis.BoundedTest

@[expose] public section

/-! Fixed-pin integrability of the reflected weighted energy, the Green error and the bottom trace. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof

theorem chartJacobian_measurable (F : ℂ → ℂ) : Measurable (chartJacobian F) := by
  let f := fun z : ℂ => fderiv ℝ F z 1
  let h := fun z : ℂ => fderiv ℝ F z Complex.I
  have hf : Measurable f := measurable_fderiv_apply_const ℝ F 1
  have hh : Measurable h := measurable_fderiv_apply_const ℝ F Complex.I
  exact (((Complex.continuous_re.measurable.comp hf).mul (Complex.continuous_im.measurable.comp hh)).sub
    ((Complex.continuous_re.measurable.comp hh).mul (Complex.continuous_im.measurable.comp hf)))

theorem fluxX_measurable {F : ℂ → ℂ} (hF : Measurable F) (V : ℂ → ℝ) :
    Measurable (fluxX F V) := by
  have hm : Continuous (fun q : (ℂ →L[ℝ] ℝ) × ℂ => q.1 q.2) := continuous_fst.clm_apply continuous_snd
  exact hm.measurable.comp (((measurable_fderiv ℝ V).comp hF).prodMk
    (measurable_const.mul (measurable_fderiv_apply_const ℝ F Complex.I)))

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- All area densities are integrable even on the full open-height rectangle. The
individual pinned dominators may depend on the pin radius and the chart scale. -/
theorem exterior_density_integrable {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) :
    ∃ Y > 0, ∀ {y a e s δ β : ℝ} (hy : 0 < y) (ha : 0 < a), y ≤ Y → 4*a ≤ 1 →
      e ∈ Ioo (0:ℝ) (1/64) → δ ≤ 1 → β ≤ 1 →
      ∀ {b : RealField} (V : DiskObstacle e s b), (∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1) →
      (∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) →
      let D := C.scaledChart hy
      let Ξ := D.reflectedMap
      let G := rescaleGraph g (C.F 0) (C.rayRadius y)
      (∀ w ∈ upperRect (4*a) 0, ‖Ξ w‖ < 1/64) →
      (∀ w ∈ upperRect (4*a) 0, β*|w.re| ≤ w.im → V.value (Ξ w) = 0) →
      (∀ w ∈ exteriorRect a, 0 < V.value (Ξ w) → DifferentiableAt ℝ G (D.F (conj w)).re) →
      let q := exteriorWeight ha
      let A := exteriorRect a
      IntegrableOn (greenGradient Ξ V.value q) A ∧ IntegrableOn (greenPotential Ξ V.value q) A ∧
      IntegrableOn (greenError Ξ V.value q) A ∧
      IntegrableOn (fun z : ℂ => (traceCutoff a ha z.re)^2*V.value (Ξ z)^2/z.re^4) A ∧
      IntegrableOn (fun z : ℂ => q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2*gradientPair V.value V.value (Ξ z))) A ∧
      ∀ t ∈ Ioc (0:ℝ) (4*a), IntegrableOn (greenBottom Ξ V.value q t) (Icc (-(4*a)) (4*a)) := by
  obtain ⟨Y,hY,HS⟩ := C.scaled_compact_stretch hg.continuous hs
  refine ⟨Y,hY,?_⟩
  intro y a e s δ β hy ha hyY ha' he hδ hβ b V hb H D Ξ G hsmall hcone hdiff q A
  let R := 4*a
  let hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy)
  have he' : e ≤ 1/2 := by linarith [he.2]
  obtain ⟨d,hd,hstrip⟩ := C.reflected_central_strip hy he.1 he' hG.continuous V hβ hcone
  obtain ⟨M,hM,Hstretch⟩ := HS hy ((mul_le_of_le_one_right hy.le ha').trans hyY) hd
  have hPV := pin_gradient_bound he.1 (by norm_num : (0:ℝ) < 1/16) (by norm_num) (by linarith [he.2])
    zero_lt_one le_rfl V hb (fun z hz hρ => (H z hz hρ).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖z‖)]))
  let v := V.value ∘ Ξ
  let P := A ∩ {z | 0 < v z}
  let K := upperRect R 0 ∩ {z : ℂ | d ≤ |z.re|}
  have hK : IsCompact K := (upperRect_compact R 0).inter_right
    (isClosed_le continuous_const Complex.continuous_re.abs)
  have hm (z : ℂ) (hz : z ∈ P) : z ∈ K := ⟨hz.1.1,hstrip _ hz.1.1 hz.2⟩
  have hne (z : ℂ) (hz : z ∈ K) : z.re ≠ 0 := abs_pos.mp (hd.trans_le hz.2)
  have bdd {f : ℂ → ℝ} (hc : ContinuousOn f K) : BoundedOnRegion P f := by
    obtain ⟨T,HT⟩ := hK.bddAbove_image hc.abs
    exact ⟨max T 0,le_max_right ..,fun z hz => (HT (mem_image_of_mem _ (hm z hz))).trans (le_max_left ..)⟩
  have hqc (z : ℂ) (hz : z ∈ K) : ContDiffAt ℝ 1 q z :=
    (((traceCutoff a ha).contDiff.comp Complex.reCLM.contDiff).contDiffAt).div Complex.reCLM.contDiff.contDiffAt (hne _ hz)
  have bq : BoundedOnRegion P q := bdd (fun z hz => (hqc _ hz).continuousAt.continuousWithinAt)
  have bdq (v : ℂ) : BoundedOnRegion P (fun z => fderiv ℝ q z v) := bdd (fun z hz =>
    ((hqc _ hz).continuousAt_fderiv one_ne_zero |>.clm_apply continuousAt_const).continuousWithinAt)
  have bxi : BoundedOnRegion P (fun z : ℂ => (z.re)⁻¹) :=
    bdd (fun z hz => (Complex.continuous_re.continuousAt.inv₀ (hne _ hz)).continuousWithinAt)
  have bv : BoundedOnRegion P v := ⟨s,(V.bounds 0).1.trans (V.bounds 0).2,fun z hz =>
    (abs_of_pos hz.2).trans_le (V.bounds _).2⟩
  let j (z : ℂ) := ‖deriv (C.scaledMap y) (conj z)‖^2
  have bj : BoundedOnRegion P j := by
    refine ⟨M^2,sq_nonneg _,fun z hz => ?_⟩
    change |‖deriv (C.scaledMap y) (conj z)‖^2| ≤ M^2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq₀ (norm_nonneg _) hM.le).mpr (Hstretch hz.1.1 (hstrip _ hz.1.1 hz.2) hz.1.2)
  have chartJ (z : ℂ) (hz : z ∈ P) : chartJacobian Ξ z = j z := by
    have H := D.reflected_jacobian hz.1.2 (hdiff _ hz.1 hz.2)
    rwa [show (D.F : ℂ → ℂ) = C.scaledMap y from funext (C.scaledChart_apply hy)] at H
  have bJ : BoundedOnRegion P (chartJacobian Ξ) := by
    obtain ⟨N,hN,H⟩ := bj
    exact ⟨N,hN,fun z hz => (chartJ z hz) ▸ H z hz⟩
  have boundV {w : ℂ} (hw : w ∈ P) : ‖fderiv ℝ V.value (Ξ w)‖ ≤ 640 := by
    have hn := hsmall w hw.1.1
    have hpin : e < ‖Ξ w‖ := by
      by_contra! h
      have hh := V.boundary _ (fun h' => h.not_gt h'.1)
      rw [capLift_inner s (h.trans he')] at hh
      exact hw.2.ne' hh
    linarith [hPV (Ξ w) hpin (by linarith)]
  let pG := gradientPair V.value V.value ∘ Ξ
  have bpG : BoundedOnRegion P pG := by
    refine ⟨2*640^2,by norm_num,fun w hw => ?_⟩
    have h₁ := (fderiv ℝ V.value (Ξ w)).le_opNorm 1
    have h₂ := (fderiv ℝ V.value (Ξ w)).le_opNorm Complex.I
    rw [norm_one,mul_one] at h₁; rw [Complex.norm_I,mul_one] at h₂
    have h₁' := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤640)).mpr (h₁.trans (boundV hw))
    have h₂' := (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0:ℝ)≤640)).mpr (h₂.trans (boundV hw))
    rw [Real.norm_eq_abs,sq_abs] at h₁' h₂'
    change |gradientPair V.value V.value (Ξ w)| ≤ 2*640^2
    rw [abs_of_nonneg (gradientPair_nonneg ..)]
    dsimp [gradientPair,spatialD]; nlinarith only [h₁',h₂']
  let c := 640*((2+2*(L:ℝ))*M)
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have bndFlux (w : ℂ) (hw : w ∈ P) : ‖fderiv ℝ V.value (Ξ w)‖*((2+2*(L:ℝ))*‖deriv D.F (conj w)‖) ≤ c := by
    rw [show (D.F : ℂ → ℂ) = C.scaledMap y from funext (C.scaledChart_apply hy)]
    exact mul_le_mul (boundV hw) (mul_le_mul_of_nonneg_left (Hstretch hw.1.1 (hm w hw).2 hw.1.2) (by positivity))
      (by positivity) (by norm_num)
  have bX : BoundedOnRegion P (fluxX Ξ V.value) := ⟨c,hc,fun w hw =>
    (D.fluxX_reflected_bound hG hw.1.2 (hdiff _ hw.1 hw.2) V.value).trans (bndFlux w hw)⟩
  have bY : BoundedOnRegion P (fluxY Ξ V.value) := ⟨c,hc,fun w hw =>
    (D.fluxY_reflected_bound hG hw.1.2 (hdiff _ hw.1 hw.2) V.value).trans (bndFlux w hw)⟩
  have mΞ := (D.reflectedMap_continuous hG.continuous).measurable
  have mv : Measurable v := V.continuous.measurable.comp mΞ
  have mpG : Measurable pG := (gradientPair_measurable _).comp mΞ
  have mq := exteriorWeight_measurable ha
  have mj : Measurable j := (((measurable_deriv (C.scaledMap y)).comp Complex.continuous_conj.measurable).norm).pow_const _
  have full {f : ℂ → ℝ} (hf : Measurable f) (hP : BoundedOnRegion P f) (hz : ∀ w, v w = 0 → f w = 0) :
      IntegrableOn f A :=
    BoundedOnRegion.integrableOn_of_zero_off (P := {z | 0 < v z}) hf
      (measure_ne_top_of_subset inter_subset_left (upperRect_compact R 0).measure_ne_top)
      (measurableSet_exteriorRect a) hP (fun w _ hp => hz w (le_antisymm (le_of_not_gt hp) (V.bounds _).1))
  have hzG (w : ℂ) (hw : v w = 0) : pG w = 0 := at_zero_gradientPair (fun z => (V.bounds z).1) hw
  refine ⟨full ((mq.pow_const 2).mul ((chartJacobian_measurable Ξ).mul mpG)) (bq.sq.mul (bJ.mul bpG))
        (fun w hw => by change q w^2*(chartJacobian Ξ w*pG w)=0; rw [hzG w hw]; ring),
    full ((mq.pow_const 2).mul (mv.mul (chartJacobian_measurable Ξ))) (bq.sq.mul (bv.mul bJ))
        (fun w hw => by change q w^2*(v w*chartJacobian Ξ w)=0; rw [hw]; ring),?_,?_,?_,?_⟩
  · have mX := fluxX_measurable mΞ V.value
    have mY := fluxY_measurable mΞ V.value
    apply full (((measurable_const.mul mq).mul mv).mul (((measurable_fderiv_apply_const ℝ q 1).mul mX).add
      ((measurable_fderiv_apply_const ℝ q Complex.I).mul mY)))
    · exact (((BoundedOnRegion.const 2).mul bq).mul bv).mul (((bdq 1).mul bX).add ((bdq Complex.I).mul bY))
    · intro w hw; change 2*q w*v w*_ = 0; rw [hw]; ring
  · let f (z : ℂ) := (q z*(z.re)⁻¹)^2*v z^2
    have he (z : ℂ) : (traceCutoff a ha z.re)^2*V.value (Ξ z)^2/z.re^4 = f z := by
      unfold f q exteriorWeight v; dsimp only [Function.comp_apply]; ring
    simp_rw [he]
    exact full (((mq.mul (Complex.continuous_re.measurable.inv)).pow_const 2).mul (mv.pow_const 2))
      ((bq.mul bxi).sq.mul bv.sq) (fun w hw => by simp [f,hw])
  · exact full ((mq.pow_const 2).mul (mj.mul mpG)) (bq.sq.mul (bj.mul bpG)) (fun w hw => by
      change q w^2*(j w*pG w)=0; rw [hzG w hw]; ring)
  · intro t ht
    let T (u : ℝ) : ℂ := ⟨u,t⟩
    have hmT : Measurable T := (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).measurable
    have B0 : BoundedOnRegion P (fun w : ℂ => q w^2*v w*fluxY Ξ V.value w) := (bq.sq.mul bv).mul bY
    obtain ⟨N,hN,HN⟩ := B0
    apply BoundedOnRegion.integrableOn_of_zero_off (P := {u | 0 < v (T u)})
      (((mq.pow_const 2).mul mv |>.mul (fluxY_measurable mΞ V.value)).comp hmT) isCompact_Icc.measure_ne_top measurableSet_Icc
    · exact ⟨N,hN,fun x hx => HN (T x) ⟨⟨⟨hx.1.1,hx.1.2,ht.1.le,ht.2⟩,ht.1⟩,hx.2⟩⟩
    · intro x _ h
      have hh : v (T x) = 0 := le_antisymm (le_of_not_gt h) (V.bounds _).1
      change q (T x)^2*v (T x)*_ = 0; rw [hh]; ring

end CornerChart
end Muskat.Proof
