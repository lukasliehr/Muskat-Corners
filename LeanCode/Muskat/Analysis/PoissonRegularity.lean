module

public import Muskat.Analysis.RegularLimit
public import Muskat.Analysis.BoundedLaplacian

@[expose] public section

/-! # Interior C¹ regularity for the bounded-source weak Poisson equation

Mollification preserves the source bounds in smaller balls. At each scale
harmonic replacement controls the derivative. This makes the derivatives of
the mollifications converge locally uniformly together with their values.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric ContinuousLinearMap
open scoped ContDiff Laplacian Topology Convolution NNReal
namespace Muskat.Proof

theorem gradient_disk_estimate {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    {x : ℂ} {r e : ℝ} (hr : 0 < r) (he : 0 < e)
    (h₁ : ∀ z ∈ ball x r, (Δ f) z ∈ Icc 0 1) (h₂ : ∀ z ∈ ball x r, (Δ g) z ∈ Icc 0 1)
    (h : ∀ z ∈ sphere x r, |f z-g z| ≤ e) :
    ‖fderiv ℝ f x - fderiv ℝ g x‖ ≤ 96*r + 8*e/r :=
  gradient_compare_of_replacement_errors hf.continuous hg.continuous x hr he h
    (classical_poisson_gradient_error hf x hr h₁) (classical_poisson_gradient_error hg x hr h₂)

/-- Smooth approximations whose Laplacians lie in [0,1] on compact
subsets have locally uniformly convergent derivatives whenever their
values converge locally uniformly. -/
theorem poisson_regular_limit {U : Set ℂ} (hU : IsOpen U) {f : ℕ → ℂ → ℝ} {v : ℂ → ℝ}
    (hc : ∀ n, ContDiff ℝ 2 (f n)) (hv : TendstoLocallyUniformlyOn f v atTop U)
    (hb : ∀ x ∈ U, ∃ t > 0, closedBall x (3*t) ⊆ U ∧
      ∀ᶠ n in atTop, ∀ z ∈ closedBall x (3*t), (Δ (f n)) z ∈ Icc 0 1) :
    ContDiffOn ℝ 1 v U := by
  let D n := fderiv ℝ (f n)
  let G x := atTop.limUnder (fun n => D n x)
  have hD : TendstoLocallyUniformlyOn D G atTop U := by
    apply local_uniform_of_local_cauchy
    intro x hx ε hε
    obtain ⟨t,ht,htU,hphase⟩ := hb x hx
    let r := min t (ε/384)
    have hr : 0 < r := lt_min ht (by positivity)
    let e := ε*r/32
    have he : 0 < e := by dsimp [e]; positivity
    have H := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hv _ htU (isCompact_closedBall _ _)
    obtain ⟨N,hN⟩ := Metric.uniformCauchySeqOn_iff.mp H.uniformCauchySeqOn e he
    obtain ⟨M,hM⟩ := eventually_atTop.mp hphase
    refine ⟨t,ht,(ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : t ≤ 3*t))).trans htU,
      max N M,?_⟩
    intro m hm n hn y hy
    have inc : closedBall y r ⊆ closedBall x (3*t) := by
      apply closedBall_subset_closedBall'
      linarith [mem_ball.mp hy,(min_le_left t (ε/384))]
    have cmp := gradient_disk_estimate (hc m) (hc n) (x := y) hr he
      (fun z hz => hM m ((le_max_right ..).trans hm) z (inc (ball_subset_closedBall hz)))
      (fun z hz => hM n ((le_max_right ..).trans hn) z (inc (ball_subset_closedBall hz)))
      (fun z hz => (hN m ((le_max_left ..).trans hm) n ((le_max_left ..).trans hn) z
        (inc (sphere_subset_closedBall hz))).le)
    rw [dist_eq_norm]
    have hdiv : 8*e/r = ε/4 := by dsimp [e]; field_simp; ring
    rw [hdiv] at cmp
    exact cmp.trans_lt (by linarith [min_le_right t (ε/384)])
  have hdiff (x : ℂ) (hx : x ∈ U) : HasFDerivAt v (G x) x :=
    hasFDerivAt_of_tendstoLocallyUniformlyOn hU hD
      (fun n y _ => ((hc n).differentiable (by decide) y).hasFDerivAt)
      (fun _ hy => hv.tendsto_at hy) hx
  apply (contDiffOn_succ_iff_fderiv_of_isOpen (n := 0) hU).mpr
  refine ⟨fun x hx => (hdiff x hx).differentiableAt.differentiableWithinAt,by simp,?_⟩
  apply contDiffOn_zero.mpr
  exact (hD.continuousOn (Frequently.of_forall fun n => (hc n).continuous_fderiv (by decide) |>.continuousOn)).congr
    (fun x hx => (hdiff x hx).fderiv)

def smoothingRadius (n : ℕ) : ℝ := 1/((n:ℝ)+1)
theorem smoothingRadius_pos (n : ℕ) : 0 < smoothingRadius n := by unfold smoothingRadius; positivity
def smoothingBump (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨smoothingRadius n/2,smoothingRadius n,half_pos (smoothingRadius_pos n),half_lt_self (smoothingRadius_pos n)⟩

/-- A bounded global representative with weak Laplacian in [0,1] on U
has a C¹ representative on U. Values outside U need only be measurable. -/
theorem bounded_poisson_representative {u h : ℂ → ℝ} {U : Set ℂ} (hU : IsOpen U)
    (hu : LocallyIntegrable u) (hh : LocallyIntegrable h) (he : WeakLap U u h)
    {M : ℝ} (hM : 0 ≤ M) (H : ∀ᵐ z ∂volume, u z ∈ Icc 0 M)
    (hs : ∀ᵐ z ∂volume, h z ∈ Icc 0 1) :
    ∃ v : ℂ → ℝ, v =ᵐ[volume] u ∧ ContDiffOn ℝ 1 v U ∧ ∀ z ∈ U, v z ∈ Icc 0 M := by
  let f (n : ℕ) := u ⋆[lsmul ℝ ℝ] (smoothingBump n).normed volume
  have hc (n : ℕ) : ContDiff ℝ 2 (f n) := (smoothingBump n).hasCompactSupport_normed.contDiff_convolution_right
    _ hu ((smoothingBump n).contDiff_normed (n := 2))
  have hr : Tendsto smoothingRadius atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hb (n : ℕ) (z : ℂ) : f n z ∈ Icc 0 M := mollifier_bounds hu H (smoothingBump n) z
  have hp (x : ℂ) (hx : x ∈ U) : ∃ t > 0, closedBall x (3*t) ⊆ U ∧
      ∀ᶠ n in atTop, ∀ z ∈ closedBall x (3*t), (Δ (f n)) z ∈ Icc 0 1 := by
    obtain ⟨R,hR,hRU⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
    let t := R/4
    have ht : 0 < t := by dsimp [t]; positivity
    refine ⟨t,ht,(closedBall_subset_closedBall (by dsimp [t]; linarith : 3*t ≤ R)).trans hRU,?_⟩
    filter_upwards [hr.eventually_lt_const ht] with n hn
    intro z hz
    have inc : closedBall z (smoothingBump n).rOut ⊆ U := by
      apply Subset.trans (closedBall_subset_closedBall' (y := x) (ε₂ := R) ?_) hRU
      change smoothingRadius n+dist z x ≤ R
      dsimp [t] at hn hz
      linarith [mem_closedBall.mp hz]
    change (Δ (u ⋆[lsmul ℝ ℝ] (smoothingBump n).normed volume)) z ∈ _
    rw [mollifier_laplacian hu he _ inc]
    exact mollifier_bounds hh hs _ z
  have ha : ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (u z)) := by
    have H' := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (φ := smoothingBump)
      (K := 2) hr (Eventually.of_forall fun n => by change smoothingRadius n ≤ 2*(smoothingRadius n/2); linarith) hu
    filter_upwards [H'] with z hz
    apply hz.congr
    intro n
    change (_ ⋆[lsmul ℝ ℝ] u) z = (u ⋆[lsmul ℝ ℝ] _) z
    rw [convolution_eq_swap]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_comm ..)
  obtain ⟨v,hvu,hv⟩ := local_uniform_of_ae hU ha (by
    intro x hx
    obtain ⟨t,ht,_,hp'⟩ := hp x hx
    let C := 96*t+8*(M+1)/t
    have hC : 0 ≤ C := by dsimp [C]; positivity
    refine ⟨t,ht,⟨C,hC⟩,hp'.mono ?_⟩
    intro n hn
    apply (convex_ball x t).lipschitzOnWith_of_nnnorm_fderiv_le (fun z _ => (hc n).differentiable (by decide) z)
    intro z hz
    have H' := gradient_disk_estimate (hc n) (g := fun _ => (0:ℝ)) contDiff_const (x := z) ht
      (show 0 < M+1 by linarith) (fun w hw => hn w (closedBall_subset_closedBall'
        (show t+dist z x ≤ 3*t by linarith [mem_ball.mp hz]) (ball_subset_closedBall hw)))
      (fun _ _ => by simp) (fun w _ => by simp only [sub_zero,abs_of_nonneg (hb n w).1]; linarith [(hb n w).2])
    change ‖fderiv ℝ (f n) z‖ ≤ C
    have hz₀ : fderiv ℝ (fun _ : ℂ => (0:ℝ)) z = 0 := (hasFDerivAt_const _ _).fderiv
    simpa only [hz₀,sub_zero,C] using H')
  refine ⟨v,hvu,poisson_regular_limit hU hc hv hp,fun z hz => ?_⟩
  exact isClosed_Icc.mem_of_tendsto (hv.tendsto_at hz) (Eventually.of_forall fun n => hb n z)

end Muskat.Proof
