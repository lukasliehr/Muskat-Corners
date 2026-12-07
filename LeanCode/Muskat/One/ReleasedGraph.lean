module

public import Muskat.One.Growth

@[expose] public section

/-! # The holomorphic coordinate at a released free boundary -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- The newly swept open strip between the initial and current interfaces. -/
def sweptStrip (S : OneFluid) (t : ℝ) : Set ℂ :=
  {z | S.f 0 z.re < z.im ∧ z.im < S.f t z.re}

theorem sweptStrip_isOpen (S : OneFluid) {t : ℝ} (ht : 0 ≤ t) : IsOpen (sweptStrip S t) := by
  obtain ⟨L, hL⟩ := S.lipschitz
  exact (isOpen_lt (hL.continuous.comp Complex.continuous_re) Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im ((graph_lipschitz S hL ht).continuous.comp Complex.continuous_re))

/-- The free-boundary hodograph has the real graph parameter as its boundary trace. -/
def freeHodograph (S : OneFluid) (t : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re - fderiv ℝ (witness S t) z 1, fderiv ℝ (witness S t) z Complex.I⟩

theorem freeHodograph_continuous (S : OneFluid) {t : ℝ} (ht : 0 < t) : Continuous (freeHodograph S t) := by
  have hd := (witness_spec S ht).1.continuous_fderiv (by decide)
  exact Complex.equivRealProdCLM.symm.continuous.comp
    ((Complex.continuous_re.sub (hd.clm_apply continuous_const)).prodMk (hd.clm_apply continuous_const))

theorem freeHodograph_on_top (S : OneFluid) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    freeHodograph S t (apex (S.f t) x) = (x : ℂ) := by
  let c := apex (S.f t) x
  have he : witness S t c = 0 := le_antisymm (le_of_not_gt fun h =>
    (lt_irrefl (S.f t x)) ((witness_pos_iff S ht c).mp h)) (witness_nonneg S t c)
  have hm : IsLocalMin (witness S t) c := Eventually.of_forall (fun y => he ▸ witness_nonneg S t y)
  have hd := hm.fderiv_eq_zero
  change (⟨c.re - fderiv ℝ (witness S t) c 1, fderiv ℝ (witness S t) c Complex.I⟩ : ℂ) = x
  rw [hd]; simp [c,apex]; rfl

def q (z : ℂ) := (1/2 : ℝ) * z.re^2

theorem q_deriv (z : ℂ) : HasFDerivAt q (z.re • Complex.reCLM) z := by
  have H := (((hasDerivAt_pow 2 z.re).comp_hasFDerivAt z Complex.reCLM.hasFDerivAt).const_mul (1/2 : ℝ))
  change HasFDerivAt (fun y : ℂ => (1/2 : ℝ) * y.re^2) _ z
  simpa [smul_smul, Function.comp_def] using H

theorem q_weak : WeakLap univ q (fun _ => 1) := by
  have hq : ContDiff ℝ 2 (fun z : ℂ => z.re^2) := Complex.reCLM.contDiff.pow 2
  have H := weakLap_of_contDiffAt (U := univ) MeasurableSet.univ (fun _ _ => hq.contDiffAt)
  have he : Δ (fun z : ℂ => z.re^2) = fun _ => 2 := funext laplacian_re_sq
  rw [he] at H
  change WeakLap univ (fun z : ℂ => (1/2 : ℝ) * z.re^2) _
  simpa [Pi.smul_def] using H.smul (1/2)

theorem freeHodograph_analytic (S : OneFluid) {t : ℝ} (ht : 0 < t) :
    AnalyticOnNhd ℂ (freeHodograph S t) (sweptStrip S t) := by
  let U := sweptStrip S t
  let u := witness S t
  have cu := witness_continuous S t
  have cq : Continuous q := continuous_const.mul (Complex.continuous_re.pow 2)
  have H : WeakLap U u (fun _ => 1) := by
    intro φ hφ
    rw [((witness_weak S ht.le).mono (subset_univ U)) φ hφ]
    apply setIntegral_congr_fun (sweptStrip_isOpen S ht.le).measurableSet
    intro z hz
    have hz' : z ∈ below (S.f t) \ below (S.f 0) := ⟨hz.2, not_lt.mpr hz.1.le⟩
    simp [hz']
  have hhar : HarmonicOnNhd (u-q) U := by
    apply harmonic_of_weakLap_zero (sweptStrip_isOpen S ht.le) (cu.sub cq).continuousOn
    simpa using H.sub (q_weak.mono (subset_univ U)) cu.locallyIntegrable cq.locallyIntegrable
      continuous_const.locallyIntegrable continuous_const.locallyIntegrable
  have he (z : ℂ) : (freeHodograph S t z) =
      -(fderiv ℝ (u-q) z 1 - Complex.I * fderiv ℝ (u-q) z Complex.I : ℂ) := by
    have du : DifferentiableAt ℝ u z := (witness_spec S ht).1.differentiable (by decide) z
    rw [fderiv_sub du (q_deriv z).differentiableAt, (q_deriv z).fderiv]
    apply Complex.ext <;> simp [freeHodograph,u, Complex.mul_re,Complex.mul_im]
  intro z hz
  apply ((HarmonicAt.analyticAt_complex_partial (hhar z hz)).neg).congr
  exact Eventually.of_forall (fun w => (he w).symm)

def vertical (x y : ℝ) : ℂ := ⟨x,y⟩

theorem vertical_deriv (x y : ℝ) : HasDerivAt (vertical x) Complex.I y := by
  have he : vertical x = fun a : ℝ => (x : ℂ) + (a : ℂ)*Complex.I := by funext a; exact Complex.mk_eq_add_mul_I _ _
  rw [he]
  simpa using ((Complex.ofRealCLM.hasFDerivAt (x := y)).hasDerivAt.mul_const Complex.I).const_add (x : ℂ)

theorem witness_vertical_deriv (S : OneFluid) {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    HasDerivAt ((witness S t) ∘ vertical x) ((freeHodograph S t (vertical x y)).im) y :=
  ((witness_spec S ht).1.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt y (vertical_deriv x y)

theorem freeHodograph_im_nonpos (S : OneFluid) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    (freeHodograph S t z).im ≤ 0 := by
  obtain ⟨L, hL⟩ := S.lipschitz
  have hmono : Antitone ((witness S t) ∘ vertical z.re) := by
    intro a b hab
    let e : ℂ := ⟨0,b-a⟩
    have he : (L : ℝ) * |e.re| ≤ e.im := by simp [e,hab]
    have H := witness_cone_mono S hL ht.le e he (vertical z.re a)
    have heq : vertical z.re a + e = vertical z.re b := by apply Complex.ext <;> simp [vertical,e]
    rw [heq] at H
    exact H
  exact (witness_vertical_deriv S ht z.re z.im).deriv ▸ hmono.deriv_nonpos

/-- Strict negativity on the entire swept strip, obtained componentwise from the
change in the witness along a vertical segment to the top trace. -/
theorem freeHodograph_im_neg (S : OneFluid) {t : ℝ} (ht : 0 < t) {z : ℂ}
    (hz : z ∈ sweptStrip S t) : (freeHodograph S t z).im < 0 := by
  let U := connectedComponentIn (sweptStrip S t) z
  have O : IsOpen U := (sweptStrip_isOpen S ht.le).connectedComponentIn
  have hsub := connectedComponentIn_subset (sweptStrip S t) z
  let T := S.f t z.re
  let f := witness S t ∘ vertical z.re
  have cf : Continuous f := (witness_continuous S t).comp (continuous_iff_continuousAt.mpr fun y =>
    (vertical_deriv _ y).continuousAt)
  have hT : z.im < T := hz.2
  obtain ⟨y,hy,hd⟩ := exists_hasDerivAt_eq_slope f _ hT cf.continuousOn
    (fun y _ => witness_vertical_deriv S ht z.re y)
  have hfT : f T = 0 := by
    apply le_antisymm _ (witness_nonneg S t _)
    exact le_of_not_gt fun h => (lt_irrefl T) ((witness_pos_iff S ht _).mp h)
  have hfz : 0 < f z.im := (witness_pos_iff S ht z).mpr hz.2
  have hneg : (freeHodograph S t (vertical z.re y)).im < 0 := by
    rw [hd,hfT,zero_sub]
    exact div_neg_of_neg_of_pos (neg_neg_of_pos hfz) (sub_pos.mpr hT)
  have hv : Continuous (vertical z.re) := continuous_iff_continuousAt.mpr fun y => (vertical_deriv _ y).continuousAt
  have hseg : vertical z.re '' Icc z.im y ⊆ U := by
    apply (isPreconnected_Icc.image _ hv.continuousOn).subset_connectedComponentIn
      (show z ∈ vertical z.re '' Icc z.im y from ⟨z.im,⟨le_rfl,hy.1.le⟩,rfl⟩)
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨hz.1.trans_le ha.1, ha.2.trans_lt hy.2⟩
  have wh := weakLap_zero_of_harmonic O (fun w hw => (freeHodograph_analytic S ht w (hsub hw)).harmonicAt_im)
  exact weak_strong_maximum O isPreconnected_connectedComponentIn
    (Complex.continuous_im.comp (freeHodograph_continuous S ht)).continuousOn
    (wh.subharmonic (Eventually.of_forall fun _ => le_rfl)) (fun w _ => freeHodograph_im_nonpos S ht w)
    ⟨_,hseg ⟨y,⟨hy.1.le,le_rfl⟩,rfl⟩,hneg⟩ z (mem_connectedComponentIn hz)

end Muskat.Proof
