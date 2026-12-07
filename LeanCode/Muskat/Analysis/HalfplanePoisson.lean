module

public import Muskat.Analysis.Halfplane

import all Mathlib.MeasureTheory.Measure.ResolventTransform

@[expose] public section

/-! # Poisson representation on the lower half-plane

The scaled formula is continuous up to the boundary by dominated
convergence. Its harmonicity follows from the holomorphic resolvent
transform of a finite, weighted measure on the real axis.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Complex InnerProductSpace Real
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

def halfPoisson (k : ℝ → ℝ) (z : ℂ) : ℝ :=
  π⁻¹ * ∫ v : ℝ, k (z.re - z.im * v) * (1+v^2)⁻¹

theorem halfPoisson_continuous {k : ℝ → ℝ} (hk : Continuous k)
    {M : ℝ} (hM : ∀ u, |k u| ≤ M) : Continuous (halfPoisson k) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun v : ℝ => M * (1+v^2)⁻¹)
  · intro z
    apply Continuous.aestronglyMeasurable
    fun_prop (disch := intros; positivity)
  · intro z
    filter_upwards with v
    simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1+v^2)⁻¹)] using
      mul_le_mul_of_nonneg_right (hM (z.re-z.im*v)) (by positivity : 0 ≤ (1+v^2)⁻¹)
  · exact integrable_inv_one_add_sq.const_mul M
  · filter_upwards with v
    fun_prop

theorem halfPoisson_real (k : ℝ → ℝ) (x : ℝ) : halfPoisson k x = k x := by
  simp [halfPoisson, integral_const_mul]
  field_simp

theorem halfPoisson_bound {k : ℝ → ℝ} {M : ℝ} (hM : ∀ u, |k u| ≤ M) (z : ℂ) :
    |halfPoisson k z| ≤ M := by
  have H := norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul M) (f := fun v : ℝ =>
    k (z.re - z.im*v) * (1+v^2)⁻¹) (ae_of_all _ fun v => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1+v^2)⁻¹)]
      exact mul_le_mul_of_nonneg_right (hM _) (by positivity))
  rw [integral_const_mul, integral_univ_inv_one_add_sq, Real.norm_eq_abs] at H
  rw [halfPoisson, abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
  calc
    _ ≤ π⁻¹ * (M*π) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = M := by field_simp

theorem halfPoisson_formula (k : ℝ → ℝ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    halfPoisson k ⟨x,-y⟩ = π⁻¹ * ∫ u : ℝ, k u * y / ((u-x)^2+y^2) := by
  let G := fun u : ℝ => k u * y / ((u-x)^2+y^2)
  have he (v : ℝ) : k (x+y*v) * (1+v^2)⁻¹ = y * G (x+y*v) := by
    dsimp [G]
    rw [add_sub_cancel_left, mul_pow]
    field_simp
    ring
  dsimp only [halfPoisson, Complex.re, Complex.im]
  simp only [neg_mul, sub_neg_eq_add, he, integral_const_mul]
  have changeVars := Measure.integral_comp_mul_left (fun u => G (x+u)) y
  rw [changeVars, integral_add_left_eq_self, abs_of_pos (inv_pos.mpr hy), smul_eq_mul]
  field_simp [hy.ne']
  simp [G, mul_comm]

def boundaryDensity (k : ℝ → ℝ) (u : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (k u * (1+u^2)⁻¹)

theorem finite_boundaryMeasure {k : ℝ → ℝ} (hk : Continuous k)
    (hn : ∀ u, 0 ≤ k u) {M : ℝ} (hM : ∀ u, |k u| ≤ M) :
    IsFiniteMeasure (volume.withDensity (boundaryDensity k)) := by
  apply isFiniteMeasure_withDensity
  have hm : Continuous (fun u : ℝ => k u * (1+u^2)⁻¹) := by fun_prop (disch := intros; positivity)
  apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
    (ae_of_all _ fun u => mul_nonneg (hn u) (by positivity))).mpr
  apply (integrable_inv_one_add_sq.const_mul M).mono' hm.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1+u^2)⁻¹)]
  exact mul_le_mul_of_nonneg_right (hM u) (by positivity)

def analyticPoisson (μ : Measure ℝ) (z : ℂ) : ℂ :=
  (μ.real univ : ℂ) * z + (1+z^2) * resolventTransform μ z

theorem analyticPoisson_analytic (μ : Measure ℝ) [IsFiniteMeasure μ] {z : ℂ}
    (hz : z.im < 0) : AnalyticAt ℂ (analyticPoisson μ) z := by
  have hm : z ∉ (algebraMap ℝ ℂ) '' μ.support := by
    rintro ⟨r, _, rfl⟩
    simp at hz
  have ho : IsOpen ((algebraMap ℝ ℂ '' μ.support)ᶜ : Set ℂ) :=
    ((algebraMap_isometry ℝ ℂ).isClosedEmbedding.isClosed_iff_image_isClosed.mp
      Measure.isClosed_support).isOpen_compl
  have ha := ((analyticOn_resolventTransform (μ := μ)).analyticAt (ho.mem_nhds hm))
  exact (analyticAt_const.mul analyticAt_id).add ((analyticAt_const.add (analyticAt_id.pow 2)).mul ha)

theorem imag_herglotz (u : ℝ) (z : ℂ) (hz : z.im < 0) :
    (z + (1 + z^2) * ((u : ℂ)-z)⁻¹).im =
      (1+u^2)*z.im/((u-z.re)^2+z.im^2) := by
  have h : (u-z.re)^2+z.im^2 ≠ 0 := by positivity [sq_pos_of_ne_zero (ne_of_lt hz)]
  simp [Complex.mul_im, Complex.inv_im, Complex.inv_re, Complex.normSq_apply, pow_two]
  field_simp
  ring_nf at h ⊢

theorem analyticPoisson_im {k : ℝ → ℝ} (hk : Continuous k)
    (hn : ∀ u, 0 ≤ k u) {M : ℝ} (hM : ∀ u, |k u| ≤ M) {z : ℂ} (hz : z.im < 0) :
    (analyticPoisson (volume.withDensity (boundaryDensity k)) z).im =
      ∫ u : ℝ, k u * z.im / ((u-z.re)^2+z.im^2) := by
  let μ := volume.withDensity (boundaryDensity k)
  letI : IsFiniteMeasure μ := finite_boundaryMeasure hk hn hM
  have hp : z ∉ algebraMap ℝ ℂ '' μ.support := by rintro ⟨r,_,rfl⟩; simp at hz
  have hi := integrable_resolvent (μ := μ) hp
  have hre : ∀ u : ℝ, resolvent z u = ((u : ℂ)-z)⁻¹ := fun u => by
    simp [resolvent, Ring.inverse_eq_inv]
  have hμ : Measurable (boundaryDensity k) := by
    change Measurable (fun u : ℝ => ENNReal.ofReal (k u * (1+u^2)⁻¹))
    fun_prop
  have hμf : ∀ᵐ u ∂(volume : Measure ℝ), boundaryDensity k u < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have hI : analyticPoisson μ z = ∫ u : ℝ, z + (1+z^2)*resolvent z u ∂μ := by
    rw [integral_add (integrable_const z) (hi.const_mul _), integral_const, integral_const_mul]
    simp [analyticPoisson, resolventTransform, Measure.real, Complex.real_smul]
  change (analyticPoisson μ z).im = _
  have hh : Integrable (fun u : ℝ => z + (1+z^2)*resolvent z u) μ :=
    (integrable_const z).add (hi.const_mul (1+z^2))
  rw [hI]
  change Complex.imCLM (∫ u : ℝ, z + (1+z^2)*resolvent z u ∂μ) = _
  rw [← Complex.imCLM.integral_comp_comm hh]
  change (∫ u : ℝ, (z + (1+z^2)*resolvent z u).im ∂volume.withDensity _) = _
  rw [integral_withDensity_eq_integral_toReal_smul hμ hμf]
  congr 1
  funext u
  rw [hre, imag_herglotz u z hz]
  have hnn : 0 ≤ k u * (1+u^2)⁻¹ := mul_nonneg (hn u) (by positivity)
  simp only [boundaryDensity, ENNReal.toReal_ofReal hnn, smul_eq_mul]
  field_simp [show 1+u^2 ≠ 0 by positivity]

theorem halfPoisson_harmonic {k : ℝ → ℝ} (hk : Continuous k) (hn : ∀ u, 0 ≤ k u)
    {M : ℝ} (hM : ∀ u, |k u| ≤ M) :
    HarmonicOnNhd (halfPoisson k) {z : ℂ | z.im < 0} := by
  let μ := volume.withDensity (boundaryDensity k)
  letI : IsFiniteMeasure μ := finite_boundaryMeasure hk hn hM
  intro z hz
  have ha := (analyticPoisson_analytic μ hz).harmonicAt_im.const_smul (c := -π⁻¹)
  apply (harmonicAt_congr_nhds (f₂ := fun w => -π⁻¹ * (analyticPoisson μ w).im) ?_).mpr ha
  filter_upwards [(isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz] with w hw
  change w.im < 0 at hw
  have H := halfPoisson_formula k w.re (neg_pos.mpr hw)
  rw [neg_neg] at H
  rw [show w = (⟨w.re,w.im⟩ : ℂ) from rfl, H, analyticPoisson_im hk hn hM hw]
  simp only [mul_neg, neg_div, integral_neg, neg_mul, neg_sq]
  
/-- A bounded harmonic correction on the lower half-plane is given by the
Poisson averages of its trace, including for nondecaying trace data. -/
theorem eq_halfPoisson_of_bounded {h : ℂ → ℝ} (hc : Continuous h)
    (hh : HarmonicOnNhd h {z : ℂ | z.im < 0}) (hn : ∀ u : ℝ, 0 ≤ h u)
    {M : ℝ} (hb : ∀ z, |h z| ≤ M) :
    EqOn h (halfPoisson (fun u : ℝ => h u)) {z : ℂ | z.im < 0} := by
  let k := fun u : ℝ => h u
  let P := halfPoisson k
  let U := {z : ℂ | z.im < 0}
  have hU : IsOpen U := isOpen_lt Complex.continuous_im continuous_const
  have hY (z : ℂ) (hz : z ∈ U) : z.im ≤ 0 := le_of_lt hz
  have hk : Continuous k := hc.comp Complex.continuous_ofReal
  have hp := halfPoisson_continuous hk (fun u : ℝ => hb u)
  have hP := halfPoisson_harmonic hk hn (fun u : ℝ => hb u)
  have bP (z : ℂ) : |P z| ≤ M := halfPoisson_bound (fun u : ℝ => hb u) z
  have bdy (z : ℂ) (hz : z ∈ frontier U) : h z = P z := by
    have him : z.im = 0 := frontier_lt_subset_eq Complex.continuous_im continuous_const hz
    obtain ⟨x,y⟩ := z
    dsimp at him
    subst y
    exact (halfPoisson_real k x).symm
  have cmp (f g : ℂ → ℝ) (hf : Continuous f) (hg : Continuous g)
      (hf' : HarmonicOnNhd f U) (hg' : HarmonicOnNhd g U)
      (bf : ∀ z, |f z| ≤ M) (bg : ∀ z, |g z| ≤ M)
      (edge : ∀ z ∈ frontier U, f z = g z) {w : ℂ} (hw : w ∈ U) : f w ≤ g w := by
    apply sub_nonpos.mp
    apply halfplane_harmonic_nonpos (u := f-g) (M := 2*M) hU hY _ (hf.sub hg).continuousOn
      (hf'.sub hg') _ w hw
    · intro z _
      change f z - g z ≤ _
      linarith [(abs_le.mp (bf z)).2,(abs_le.mp (bg z)).1]
    · intro z hz
      change f z - g z ≤ 0
      rw [edge z hz]
      simp
  intro w hw
  exact le_antisymm (cmp h P hc hp hh hP hb bP bdy hw)
    (cmp P h hp hc hP hh bP hb (fun z hz => (bdy z hz).symm) hw)

end Muskat.Proof
