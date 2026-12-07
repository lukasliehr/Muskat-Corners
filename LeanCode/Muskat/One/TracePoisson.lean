module

public import Muskat.One.Trace
public import Muskat.Analysis.PoissonRatio

@[expose] public section

/-! # The Poisson normal difference and the symmetrized boundary form -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric Real
open scoped Topology ENNReal NNReal
namespace Muskat.Proof

theorem integral_inverse_quadratic (x : ℝ) {y : ℝ} (hy : 0 < y) :
    (∫ v : ℝ, ((v-x)^2+y^2)⁻¹) = π/y := by
  have H := halfPoisson_formula (fun _ => 1) x hy
  simp only [halfPoisson,one_mul,integral_univ_inv_one_add_sq,inv_mul_cancel₀ pi_ne_zero] at H
  simp_rw [div_eq_mul_inv,integral_const_mul] at H
  apply (eq_div_iff hy.ne').mpr
  field_simp at H
  simpa only [one_div,mul_comm y] using H.symm

theorem translated_weight {y : ℝ} (hy : 0 < y) (x : ℝ) :
    Integrable (fun v : ℝ => ((v-x)^2+y^2)⁻¹) := by
  simpa only [sub_eq_add_neg] using (integrable_inv_sq_add_sq hy).comp_add_right (-x)

/-- One of the two terms interchanged by swapping coordinates. -/
def fluxTerm (f g : ℝ → ℝ) (y : ℝ) (z : ℝ × ℝ) :=
  (f z.1 - f z.2) * g z.1 / ((z.1-z.2)^2+y^2)

theorem fluxTerm_integrable {f g : ℝ → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ u, |f u| ≤ M) (hgm : Measurable g) (hg : Integrable g) {y : ℝ} (hy : 0 < y) :
    Integrable (fluxTerm f g y) (volume.prod volume) := by
  have hi := (measurePreserving_prod_sub (volume : Measure ℝ) volume).integrable_comp_of_integrable
    (hg.norm.mul_prod (integrable_inv_sq_add_sq hy))
  change Integrable (fun z : ℝ × ℝ => ‖g z.1‖ * ((z.2-z.1)^2+y^2)⁻¹) _ at hi
  apply (hi.const_mul (2*M)).mono'
  · unfold fluxTerm
    exact (((((hf.comp measurable_fst).sub (hf.comp measurable_snd)).mul
      (hgm.comp measurable_fst)).div
      (((measurable_fst.sub measurable_snd).pow_const 2).add measurable_const)).aestronglyMeasurable)
  filter_upwards with ⟨u,v⟩
  have h := (abs_sub _ _).trans (add_le_add (hM u) (hM v))
  change ‖(f u-f v)*g u/((u-v)^2+y^2)‖ ≤ 2*M*(‖g u‖*((v-u)^2+y^2)⁻¹)
  have he : (v-u)^2=(u-v)^2 := by ring
  simp only [Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (u-v)^2+y^2),he]
  rw [div_eq_mul_inv]
  calc
    _ ≤ (M+M)*|g u| * ((u-v)^2+y^2)⁻¹ := by gcongr
    _ = _ := by ring

/-- Exact regularized integration-by-parts identity before taking the limit at zero. -/
theorem poissonDifference_pair {f g : ℝ → ℝ} (hf : Continuous f) {M : ℝ}
    (hM : ∀ x, |f x| ≤ M) (hgm : Measurable g) (hg : Integrable g) {y : ℝ} (hy : 0 < y) :
    (∫ u : ℝ, (f u - halfPoisson f ⟨u,-y⟩)/y * g u) =
    (∫ z : ℝ × ℝ, (f z.1-f z.2)*(g z.1-g z.2)/((z.1-z.2)^2+y^2)
      ∂volume.prod volume) / (2*π) := by
  let A := fluxTerm f g y
  have hi : Integrable A (volume.prod volume) := fluxTerm_integrable hf.measurable hM hgm hg hy
  have his : Integrable (fun z : ℝ × ℝ => A z.swap) (volume.prod volume) := hi.swap
  have hswap : (∫ z, A z.swap ∂(volume : Measure ℝ).prod volume) = ∫ z, A z ∂volume.prod volume :=
    integral_prod_swap A
  have hsym (u v : ℝ) : (f u-f v)*(g u-g v)/((u-v)^2+y^2) = A (u,v)+A (v,u) := by
    dsimp [A,fluxTerm]
    rw [show (v-u)^2=(u-v)^2 by ring]
    ring
  have hfub : (∫ z : ℝ × ℝ, (f z.1-f z.2)*(g z.1-g z.2)/((z.1-z.2)^2+y^2) ∂volume.prod volume) =
      2 * ∫ u : ℝ, ∫ v : ℝ, A (u,v) := by
    calc
      _ = ∫ z : ℝ × ℝ, A z + A z.swap ∂volume.prod volume := integral_congr_ae (ae_of_all _ fun z => hsym z.1 z.2)
      _ = _ := by
        rw [integral_add hi his,hswap,integral_prod A hi,two_mul]
  have hinner (u : ℝ) : (∫ v : ℝ, A (u,v)) = π * ((f u - halfPoisson f ⟨u,-y⟩)/y*g u) := by
    let k := fun v : ℝ => ((v-u)^2+y^2)⁻¹
    have hk : Integrable k := translated_weight hy u
    have hfk : Integrable (fun v => f v * k v) := by
      refine (hk.const_mul M).mono' (by dsimp [k]; exact (hf.measurable.mul
        ((((measurable_id.sub measurable_const).pow_const 2).add measurable_const).inv)).aestronglyMeasurable) ?_
      filter_upwards with v
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤ k v by dsimp [k]; positivity)]
      exact mul_le_mul_of_nonneg_right (hM v) (by dsimp [k]; positivity)
    have hA (v : ℝ) : A (u,v) = g u * ((f u * k v) - f v*k v) := by
      dsimp [A,fluxTerm,k]
      rw [show (v-u)^2=(u-v)^2 by ring]; ring
    have hpf := halfPoisson_formula f u hy
    have hp (v : ℝ) : f v * y / ((v-u)^2+y^2) = y * (f v*k v) := by dsimp [k]; ring
    simp_rw [hp,integral_const_mul] at hpf
    simp_rw [hA,integral_const_mul,integral_sub (hk.const_mul _) hfk,integral_const_mul]
    rw [show (∫ v, k v) = π/y from integral_inverse_quadratic u hy, hpf]
    field_simp
  rw [hfub]
  simp_rw [hinner,integral_const_mul]
  field_simp

/-- The weak Dirichlet-to-Neumann pairing of a compact Lipschitz trace is
the symmetric boundary integral, with the normalization of the Poisson kernel. -/
theorem poisson_normal_pair {f g : ℝ → ℝ} {K L : ℝ≥0}
    (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hc : HasCompactSupport f) (hd : HasCompactSupport g) :
    Tendsto (fun y : ℝ => ∫ u : ℝ, (f u - halfPoisson f ⟨u,-y⟩)/y * g u)
      (𝓝[>] 0) (𝓝 (tracePairing f g)) := by
  let A (y : ℝ) (z : ℝ × ℝ) :=
    (f z.1 - f z.2)*(g z.1-g z.2)/((z.1-z.2)^2+y^2)
  have hi := integrable_traceKernel hf hg hc hd
  have hm (y : ℝ) : Measurable (A y) := by
    have H := hf.continuous.measurable
    have G := hg.continuous.measurable
    unfold A
    fun_prop
  have hlim : Tendsto (fun y : ℝ => ∫ z, A y z ∂volume.prod volume)
      (𝓝[>] 0) (𝓝 (∫ z, traceKernel f g z ∂volume.prod volume)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖traceKernel f g z‖)
      (Eventually.of_forall fun y => (hm y).aestronglyMeasurable) ?_ hi.norm ?_
    · apply Eventually.of_forall
      intro y
      filter_upwards with ⟨u,v⟩
      rcases eq_or_ne u v with rfl | huv
      · simp [A, traceKernel]
      · simp only [A,traceKernel,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg (u-v)),
          abs_of_nonneg (add_nonneg (sq_nonneg (u-v)) (sq_nonneg y))]
        exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr huv))
          (le_add_of_nonneg_right (sq_nonneg y))
    · filter_upwards with ⟨u,v⟩
      rcases eq_or_ne u v with rfl | huv
      · simpa [A,traceKernel] using
          (tendsto_const_nhds : Tendsto (fun _ : ℝ => (0 : ℝ)) (𝓝[>] 0) (𝓝 0))
      · have hcont : ContinuousAt (fun y : ℝ => A y (u,v)) 0 := by
          unfold A
          apply ContinuousAt.div continuousAt_const (by fun_prop)
          simpa using pow_ne_zero 2 (sub_ne_zero.mpr huv)
        simpa [A,traceKernel] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  obtain ⟨M,hM⟩ := hf.continuous.bounded_above_of_compact_support hc
  apply (hlim.div_const (2*π)).congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
  exact (poissonDifference_pair hf.continuous hM hg.continuous.measurable
    (hg.continuous.integrable_of_hasCompactSupport hd) hy).symm

end Muskat.Proof
