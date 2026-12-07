module

public import Muskat.One.WeissLimits

@[expose] public section

/-! # Extension of a locally stationary blow-up and its energy -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem eval_loc {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F] {f : ℕ → E → F} {g : E → F}
    (h : TendstoLocallyUniformly f g atTop) (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ x)

theorem radialDefect_rescale {u : ℂ → ℝ} (cu : Differentiable ℝ u) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    radialDefect (rescaleField u 0 r) z = radialDefect u (r • z)/r^2 := by
  change spatialD z (rescaleField u 0 r) z - 2*rescaleField u 0 r z = _
  rw [spatialD_rescaleField cu 0 hr]
  simp only [scalePoint,zero_add,rescaleField,radialDefect,spatialD,map_smul,smul_eq_mul]
  field_simp

theorem euler_ray {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (he : ∀ z ∈ ball 0 1, radialDefect u z = 0)
    {z : ℂ} (hz : z ∈ ball 0 1) {s : ℝ} (hs : 0 < s) (hż : s • z ∈ ball 0 1) : u (s • z) = s^2*u z := by
  let f (r : ℝ) := rescaleField u 0 r z
  have step {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b*‖z‖ < 1) : f a = f b := by
    have H (r : ℝ) (hr : r ∈ Icc a b) : HasDerivAt f 0 r := by
      have hp := ha.trans_le hr.1
      have hball : r • z ∈ ball (0:ℂ) 1 := by
        rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hr.2 (norm_nonneg _)) hb
      simpa only [f,radialDefect_rescale (cu.differentiable (by decide)) hp,he _ hball,zero_div] using
        (scale_derivative (cu.differentiable (by decide)) hp z)
    obtain ⟨y,hy,hy'⟩ := exists_hasDerivAt_eq_slope f (fun _ => 0) hab (fun x hx => (H x hx).continuousAt.continuousWithinAt)
      (fun x hx => H x (Ioo_subset_Icc_self hx))
    have heq := (eq_div_iff (sub_ne_zero.mpr hab.ne')).mp hy'
    linarith
  have hs' : f s = f 1 := by
    rcases lt_trichotomy s 1 with h | rfl | h
    · exact step hs h (by simpa using mem_ball_zero_iff.mp hz)
    · rfl
    · exact (step zero_lt_one h (by simpa [norm_smul,abs_of_pos hs] using mem_ball_zero_iff.mp hż)).symm
  simp [f,rescaleField,scalePoint] at hs'
  exact (div_eq_iff (pow_ne_zero _ hs.ne')).mp hs' |>.trans (mul_comm ..)

/-- A profile with vanishing dissipation on the unit disk agrees there with an
entire homogeneous profile. A second blow-up gives the extension, so its graph
and weak source are automatically reconstructed. -/
theorem stationary_extension {L : ℝ≥0} (P : GraphObstacle L) {s t : ℝ} (hi : P.initial = tangentGraph s t)
    (hz : P.current 0 = 0) (hD : weissDissipation P.u = 0) :
    ∃ Q : GraphObstacle L, HomogeneousQuadratic Q.u ∧ Q.initial = P.initial ∧ Q.current 0 = 0 ∧
      EqOn Q.u P.u (ball 0 1) := by
  let r (n : ℕ) := (1/2:ℝ)^n
  have hr {n : ℕ} : 0 < r n := by dsimp [r]; positivity
  have hr1 (n : ℕ) : r n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  let U (n : ℕ) := P.rescale 0 (r := r n) hr
  have hold n : (U n).initial = P.initial := by
    funext x
    change rescaleGraph P.initial 0 (r n) x = P.initial x
    simp [rescaleGraph,hi,tangentGraph_mul_pos s t x (hr (n := n)),hr.ne']
  have h00 (n : ℕ) : (U n).current 0 = 0 := by simp [U,GraphObstacle.rescale,rescaleGraph,hz]
  obtain ⟨Q,σ,hσ,hI,hC,hu,_⟩ := GraphObstacle.compactness U (M := 0) (by simp [hold,hi,tangentGraph]) (by simp [h00])
  have he := euler_on_ball_of_zero P.smooth hD
  refine ⟨Q,?_,funext (fun x => tendsto_nhds_unique (eval_loc hI x) (by simp [hold])),
    tendsto_nhds_unique (eval_loc hC 0) (by simp [h00]),?_⟩
  · intro a ha z
    apply tendsto_nhds_unique (eval_loc hu (a • z))
    apply ((eval_loc hu z).const_mul (a^2)).congr'
    have hlim' := hlim.comp hσ.tendsto_atTop
    have hsmall (p : ℂ) : ∀ᶠ n in atTop, r (σ n) • p ∈ ball 0 1 := by
      have hp : Tendsto (fun n => r (σ n) • p) atTop (𝓝 0) := by simpa using hlim'.smul_const p
      exact hp (ball_mem_nhds 0 zero_lt_one)
    filter_upwards [hsmall z,hsmall (a • z)] with n hn hn'
    change a^2 * rescaleField P.u 0 (r (σ n)) z = rescaleField P.u 0 (r (σ n)) (a • z)
    have hcomm : (r (σ n)) • (a • z) = a • (r (σ n) • z) := smul_comm ..
    have hh := euler_ray P.smooth he hn ha (hcomm ▸ hn')
    simp only [rescaleField,scalePoint,zero_add,hcomm,hh]
    ring
  · intro z hz'
    apply tendsto_nhds_unique (eval_loc hu z)
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    have hh := euler_ray P.smooth he hz' (hr (n := σ n)) (show (r (σ n)) • z ∈ ball 0 1 by
      rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
      simpa using lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hr1 (σ n)) (norm_nonneg _)) (by simpa using mem_ball_zero_iff.mp hz'))
    change P.u z = rescaleField P.u 0 (r (σ n)) z
    simp only [rescaleField,scalePoint,zero_add,hh]
    field_simp [hr.ne']

end Muskat.Proof
