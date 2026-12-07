module

public import Muskat.One.PinRemoval
public import Muskat.Analysis.HalfDiskBarrier

@[expose] public section

/-! # Local gradient control for pinned obstacles with a bounded source -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

theorem weak_replacement_bounds {u h : ℂ → ℝ} (cu : Continuous u) (ih : LocallyIntegrable h)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (hu : WeakLap (ball c R) u h)
    (hs : ∀ᵐ z ∂volume.restrict (ball c R), h z ∈ Icc 0 1) :
    ∀ w ∈ ball c R, u w ≤ poissonExtension c R u w ∧ poissonExtension c R u w ≤ u w+R^2 := by
  let q (z : ℂ) := (c.re-z.re)^2
  have cq : ContDiff ℝ 2 q := (contDiff_const.sub Complex.reCLM.contDiff).pow 2
  have hq : WeakLap (ball c R) q (fun _ => 2) := by
    have H := weakLap_of_contDiffAt (U := ball c R) measurableSet_ball (u := q) (fun _ _ => cq.contDiffAt)
    have hqe : Δ q = fun _ => 2 := by
      funext y
      exact (laplacian_const_sub_comp (k := fun z : ℂ => z.re^2) (Complex.reCLM.contDiff.pow 2) c y).trans
        (laplacian_re_sq _)
    rwa [hqe] at H
  exact replacement_bounds_local cu c hR Subset.rfl (hu.subharmonic (hs.mono fun _ hz => hz.1))
    (weakSubharmonic_of_ordered_sources isOpen_ball cq.continuous.continuousOn cu.continuousOn hq hu
      continuous_const.locallyIntegrable ih (hs.mono fun z hz => by change h z ≤ 2; linarith [hz.2]))

/-- An interior height bound gives a gradient estimate at any distance from
the boundary. The source may be any measurable function between zero and one. -/
theorem weak_poisson_gradient_bound {u h : ℂ → ℝ} (cu : Continuous u) {c : ℂ} (dc : DifferentiableAt ℝ u c)
    (ih : LocallyIntegrable h) {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (hu : WeakLap (ball c r) u h)
    (hs : ∀ᵐ z ∂volume, h z ∈ Icc 0 1) (hb : ∀ w ∈ ball c r, u w ∈ Icc 0 M) :
    ‖fderiv ℝ u c‖ ≤ 48*r + 8*(M+r^2)/r := by
  have H := poisson_gradient_error_at cu c dc hr (fun ht htr _ hw =>
    weak_replacement_bounds cu ih c ht (hu.mono (ball_subset_ball htr)) (ae_restrict_of_ae hs) _ hw)
  have hp := poissonExtension_harmonic (c := c) hr cu.continuousOn
  have hg := harmonic_gradient_bound hr (show 0 < M+r^2 by positivity) hp (fun w hw => by
    obtain ⟨hl,hh⟩ := weak_replacement_bounds cu ih c hr hu (ae_restrict_of_ae hs) w hw
    rw [abs_of_nonneg ((hb w hw).1.trans hl)]
    exact hh.trans (add_le_add_left (hb w hw).2 _))
  linarith [norm_le_norm_sub_add (fderiv ℝ u c) (fderiv ℝ (poissonExtension c r u) c)]

end Muskat.Proof
