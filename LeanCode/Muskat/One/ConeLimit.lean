module

public import Muskat.One.WeissSelection

@[expose] public section

/-! # Every blow-up at a waiting corner is homogeneous and uniquely selected -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem loc_scale {u : ℕ → ℂ → ℝ} {v : ℂ → ℝ} (h : TendstoLocallyUniformly u v atTop) (r : ℝ) :
    TendstoLocallyUniformly (fun n => rescaleField (u n) 0 r) (rescaleField v 0 r) atTop :=
  (uniformContinuous_div_const' (r^2)).comp_tendstoLocallyUniformly
    (h.comp (scalePoint 0 r) (continuous_const.add (continuous_id.const_smul r)))

theorem rescale_twice (u : ℂ → ℝ) (r s : ℝ) :
    rescaleField (rescaleField u 0 r) 0 s = rescaleField u 0 (r*s) := by
  funext z; simp only [rescaleField,scalePoint,zero_add,smul_smul,mul_pow,div_div]

theorem tangent_rescale (s t : ℝ) {r : ℝ} (hr : 0 < r) :
    rescaleGraph (tangentGraph s t) 0 r = tangentGraph s t := by
  funext x
  simp [rescaleGraph,tangentGraph_mul_pos s t x hr,hr.ne']

theorem mismatch_self {L : ℝ≥0} (P : GraphObstacle L) : weissMismatch (below P.initial)ᶜ P = 0 := by
  unfold weissMismatch
  apply setIntegral_eq_zero_of_forall_eq_zero
  intro z _
  by_cases ho : z ∈ below P.initial
  · simp [density,ho]
  · by_cases hi : z ∈ below P.current
    · simp [density,ho,hi]
    · have h := (P.bounds z).2
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt (show ¬z.im < P.current z.re from hi)))] at h
      have hh := le_antisymm (by simpa using h : P.u z ≤ 0) (P.nonneg _)
      have hm : IsLocalMin P.u z := Eventually.of_forall (fun w => hh ▸ P.nonneg w)
      simp [radialDefect,hh,hm.fderiv_eq_zero]

theorem homogeneous_of_euler {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (h : ∀ z, radialDefect u z = 0) : HomogeneousQuadratic u := by
  intro r hr z
  let f (s : ℝ) := rescaleField u 0 s z
  have hd (s : ℝ) (hs : 0 < s) : HasDerivAt f 0 s := by
    simpa only [f, radialDefect_rescale (cu.differentiable (by decide)) hs, h,zero_div] using
      scale_derivative (cu.differentiable (by decide)) hs z
  obtain ⟨C,hC⟩ := isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun s hs => (hd s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hd s hs).deriv)
  have he := (hC r hr).trans (hC 1 (by norm_num)).symm
  simp only [f,rescaleField,scalePoint,zero_add,one_smul,one_pow,div_one] at he
  exact ((div_eq_iff (pow_ne_zero _ hr.ne')).mp he).trans (mul_comm ..)

/-- Constancy of the limiting energy along logarithmic scales forces every limit
profile to be homogeneous on the whole plane. -/
theorem scale_cluster_homogeneous {L : ℝ≥0} (P Q : GraphObstacle L) {e : ℝ} (he : e^2 = 1)
    {s t a : ℝ} (hi : Q.initial = tangentGraph s t)
    (hl : Tendsto (fun v => weissEnergy (below (tangentGraph s t))ᶜ (logProfile P e v).u) atTop (𝓝 a))
    (v : ℕ → ℝ) (hv : Tendsto v atTop atTop)
    (hQ : TendstoLocallyUniformly (fun n => (logProfile P e (v n)).u) Q.u atTop) :
    HomogeneousQuadratic Q.u := by
  let A := (below (tangentGraph s t))ᶜ
  have hA : MeasurableSet A := by unfold A; rw [← hi]; exact (isOpen_below Q.initial_lipschitz.continuous).measurableSet.compl
  have constE {r : ℝ} (hr : 0 < r) : weissEnergy A (rescaleField Q.u 0 r) = a := by
    let N (n : ℕ) := (logProfile P e (v n)).rescale 0 hr
    have H := loc_scale hQ r
    have hd := (gradients_of_local_uniform (fun n => (isOpen_below (N n).current_lipschitz.continuous).measurableSet.diff
      (isOpen_below (N n).initial_lipschitz.continuous).measurableSet) (fun n => (N n).smooth) (fun n => (N n).poisson) H).2
    have hm := (weiss_values_tendsto hA (fun n => (N n).smooth) (Q.rescale 0 hr).smooth H hd).1
    have hs : Tendsto (fun n => v n + e*Real.log r) atTop atTop := tendsto_atTop_add_const_right _ _ hv
    apply tendsto_nhds_unique hm
    apply (hl.comp hs).congr'
    filter_upwards with n
    change weissEnergy A (rescaleField P.u 0 (Real.exp (e*(v n+e*Real.log r)))) =
      weissEnergy A (rescaleField (rescaleField P.u 0 (Real.exp (e*v n))) 0 r)
    have heq : e*(v n+e*Real.log r) = e*v n+Real.log r := by linear_combination Real.log r * he
    rw [heq,Real.exp_add,Real.exp_log hr,rescale_twice]
  have zero {r : ℝ} (hr : 0 < r) : weissDissipation (rescaleField Q.u 0 r) = 0 := by
    let R := Q.rescale 0 hr
    have c0 := weiss_scale_variation Q hA hr
    have heq : (fun _ : ℝ => a) =ᶠ[𝓝 r] (fun v => weissEnergy A (rescaleField Q.u 0 v)) := by
      filter_upwards [Ioi_mem_nhds hr] with v hv using (constE hv).symm
    have h := (c0.congr_of_eventuallyEq heq).unique (hasDerivAt_const _ _)
    have hold : R.initial = tangentGraph s t := by change rescaleGraph Q.initial 0 r = _; rw [hi,tangent_rescale s t hr]
    change (weissDissipation R.u + weissMismatch A R)/r = 0 at h
    have hm : weissMismatch A R = 0 := by change weissMismatch (below (tangentGraph s t))ᶜ R = 0; rw [← hold,mismatch_self]
    rw [hm,add_zero,div_eq_zero_iff] at h
    exact h.resolve_right hr.ne'
  apply homogeneous_of_euler Q.smooth
  intro z
  let r := ‖z‖+1
  have hr : 0 < r := by dsimp [r]; positivity
  have hB : r⁻¹ • z ∈ ball (0:ℂ) 1 := by
    rw [mem_ball_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_lt_one hr]
    dsimp [r]; linarith
  have h := euler_on_ball_of_zero (Q.rescale 0 hr).smooth (zero hr) _ hB
  change radialDefect (rescaleField Q.u 0 r) _ = 0 at h
  rw [radialDefect_rescale (Q.smooth.differentiable (by decide)) hr,smul_inv_smul₀ hr.ne',div_eq_zero_iff] at h
  exact h.resolve_right (pow_ne_zero _ hr.ne')

end Muskat.Proof
