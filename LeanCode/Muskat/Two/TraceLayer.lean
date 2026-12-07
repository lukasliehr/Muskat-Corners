module

public import Muskat.Two.EqualSelection

@[expose] public section

/-! Compact graph layers converge to the continuous trace, in horizontal
graph coordinates. No surface-area factor occurs in this vertical flux. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

def transitionDensity := deriv Real.smoothTransition

theorem transitionDensity_continuous : Continuous transitionDensity :=
  (Real.smoothTransition.contDiff (n := 1)).continuous_deriv (by decide)

theorem transitionDensity_compact : HasCompactSupport transitionDensity := by
  apply HasCompactSupport.intro isCompact_Icc (K := Icc (0:ℝ) 1)
  intro x hx
  by_cases hn : x < 0
  · have hh : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 :=
      (eventually_lt_nhds hn).mono (fun y hy => Real.smoothTransition.zero_of_nonpos hy.le)
    exact hh.deriv_eq.trans (deriv_const _ _)
  · have hp : 1 < x := lt_of_not_ge (fun h => hx ⟨le_of_not_gt hn,h⟩)
    have hh : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 :=
      (eventually_gt_nhds hp).mono (fun y hy => Real.smoothTransition.one_of_one_le hy.le)
    exact hh.deriv_eq.trans (deriv_const _ _)

theorem transitionDensity_nonneg (x : ℝ) : 0 ≤ transitionDensity x := Real.smoothTransition.monotone.deriv_nonneg

theorem transitionDensity_integral : ∫ s, transitionDensity s = 1 := by
  have hd := (Real.smoothTransition.contDiff (n := 1)).differentiable (by decide)
  have hh := integral_of_hasDerivAt_of_tendsto (fun x => (hd x).hasDerivAt)
    (transitionDensity_continuous.integrable_of_hasCompactSupport (μ := volume) transitionDensity_compact)
    (tendsto_const_nhds.congr' ((eventually_le_atBot (0:ℝ)).mono fun x hx =>
      (Real.smoothTransition.zero_of_nonpos hx).symm))
    (tendsto_const_nhds.congr' ((eventually_ge_atTop (1:ℝ)).mono fun x hx =>
      (Real.smoothTransition.one_of_one_le hx).symm))
  simpa [transitionDensity] using hh

/-- A continuous compactly supported spatial amplitude can be sampled on a
graph by integrating normalized smooth layers immediately below approximating
graphs. Only pointwise convergence of the heights is used. -/
theorem verticalLayer_tendsto {W : ℂ → ℝ} (hW : Continuous W) (hK : HasCompactSupport W)
    {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} (hf : ∀ n, Continuous (f n))
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) :
    Tendsto (fun n : ℕ => ∫ z : ℂ, W z *
      ((n+1 : ℝ)*transitionDensity ((n+1 : ℝ)*(f n z.re-z.im)))) atTop
      (𝓝 (∫ x : ℝ, W ⟨x,g x⟩)) := by
  let R (n : ℕ) : ℝ := n+1
  have hR (n) : 0 < R n := by dsimp [R]; positivity
  let U (n : ℕ) (z : ℂ) := W z * (R n * transitionDensity (R n*(f n z.re-z.im)))
  let V (n : ℕ) (x v : ℝ) := W ⟨x,f n x-v/R n⟩ * transitionDensity v
  obtain ⟨A,hA,hAB⟩ := hK.isBounded.exists_pos_norm_lt
  obtain ⟨B,hB⟩ := hK.exists_bound_of_continuous hW
  have hk := transitionDensity_continuous.integrable_of_hasCompactSupport (μ := volume) transitionDensity_compact
  have hUc (n) : Continuous (U n) := by
    unfold U
    exact hW.mul (continuous_const.mul (transitionDensity_continuous.comp
      (continuous_const.mul (((hf n).comp Complex.continuous_re).sub Complex.continuous_im))))
  have hUi (n) : Integrable (U n) := (hUc n).integrable_of_hasCompactSupport hK.mul_right
  let F (n : ℕ) (p : ℝ × ℝ) := V n p.1 p.2
  let J := Icc (-A) A
  let major (p : ℝ × ℝ) := J.indicator (fun _ => B) p.1 * ‖transitionDensity p.2‖
  have hj : Integrable (J.indicator (fun _ => B)) := (integrableOn_const (μ := (volume : Measure ℝ))
    (s := J) (C := B) isCompact_Icc.measure_lt_top.ne).integrable_indicator measurableSet_Icc
  have hmajor : Integrable major (volume.prod volume) := hj.mul_prod hk.norm
  have hFc (n) : Continuous (F n) := by
    let l (p : ℝ × ℝ) : ℂ := ⟨p.1,f n p.1-p.2/R n⟩
    have hl : Continuous l := Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_fst.prodMk (((hf n).comp continuous_fst).sub (continuous_snd.div_const _)))
    exact (hW.comp hl).mul (transitionDensity_continuous.comp continuous_snd)
  have hm (n p) : ‖F n p‖ ≤ major p := by
    change ‖W ⟨p.1,f n p.1-p.2/R n⟩ * transitionDensity p.2‖ ≤ _
    rw [norm_mul]
    by_cases hp : p.1 ∈ J
    · exact mul_le_mul_of_nonneg_right ((hB _).trans_eq (indicator_of_mem hp (fun _ => B)).symm) (norm_nonneg _)
    · have hnot : (⟨p.1,f n p.1-p.2/R n⟩ : ℂ) ∉ tsupport W := by
        intro h
        have h₁ := (Complex.abs_re_le_norm _).trans_lt (hAB _ h)
        exact hp (abs_le.mp h₁.le)
      simp [major,hp,image_eq_zero_of_notMem_tsupport hnot]
  have hiF (n) : Integrable (F n) (volume.prod volume) :=
    hmajor.mono' (hFc n).aestronglyMeasurable (.of_forall (hm n))
  have hs (n : ℕ) (x : ℝ) : (∫ y : ℝ, U n ⟨x,y⟩) = ∫ v : ℝ, V n x v := by
    let k (v : ℝ) := W ⟨x,f n x-v/R n⟩ * transitionDensity v
    have he (y : ℝ) : U n ⟨x,y⟩ = R n * k (R n*(f n x-y)) := by
      dsimp only [U,k]; rw [mul_div_cancel_left₀ _ (hR n).ne',sub_sub_cancel]; ring
    simp_rw [he]
    rw [integral_const_mul,integral_sub_left_eq_self (fun v => k (R n*v))]
    have hh := volume.integral_comp_smul_of_nonneg k (R n) (hR := (hR n).le)
    simp only [smul_eq_mul,Module.finrank_self,pow_one] at hh
    rw [hh,← mul_assoc,mul_inv_cancel₀ (hR n).ne',one_mul]
  have heq (n : ℕ) : (∫ z, U n z) = ∫ p, F n p ∂volume.prod volume := by
    have h := (Complex.volume_preserving_equiv_real_prod.symm.integral_comp
      Complex.measurableEquivRealProd.symm.measurableEmbedding (U n)).symm
    rw [Measure.volume_eq_prod] at h
    rw [h,integral_prod _ (by
      rw [← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.symm.integrable_comp_emb
        Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr (hUi n)),integral_prod _ (hiF n)]
    exact integral_congr_ae (.of_forall (hs n))
  let target (p : ℝ × ℝ) := W ⟨p.1,g p.1⟩ * transitionDensity p.2
  have ht := tendsto_integral_of_dominated_convergence (μ := volume.prod volume) (f := target)
    major (fun n => (hFc n).aestronglyMeasurable) hmajor (fun n => .of_forall (hm n)) (by
      apply Eventually.of_forall
      intro p
      have hu : Tendsto (fun n => p.2/R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hh := (hlim p.1).sub hu
      simp only [sub_zero] at hh
      have hz := Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
        (tendsto_const_nhds (x := p.1) |>.prodMk_nhds hh)
      exact (hW.continuousAt.tendsto.comp hz).mul_const _)
  have ht' : (∫ p, target p ∂volume.prod volume) = ∫ x : ℝ, W ⟨x,g x⟩ := by
    rw [show (∫ p, target p ∂volume.prod volume) =
      (∫ x : ℝ, W ⟨x,g x⟩)*(∫ v, transitionDensity v) from integral_prod_mul (fun x : ℝ => W ⟨x,g x⟩) transitionDensity,transitionDensity_integral,mul_one]
  change Tendsto (fun n => ∫ z, U n z) _ _
  simp_rw [heq]
  rwa [← ht']

end Muskat.Two
