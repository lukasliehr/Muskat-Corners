module

public import Muskat.One.PinnedCap

@[expose] public section

/-! Classical phase equation of the pinned obstacle at positive exterior points. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate Laplacian

namespace Muskat.Proof.DiskObstacle

theorem analytic_positive_exterior {g : ℝ → ℝ} (hg : Continuous g) {ρ e s : ℝ} (hρ : 2*ρ < 5/2)
    (V : DiskObstacle e s (capSource (capCompletion (below g) (2*ρ)) (capCompletion_open (isOpen_below hg) _).measurableSet))
    {z : ℂ} (hz : z ∈ pinDomain e) (hzne : ‖z‖ < 2*ρ) (hzg : g z.re < z.im) (hV : 0 < V.value z) :
    AnalyticAt ℝ V.value z ∧ (Δ V.value) z = 1 := by
  let U := (pinDomain e : Set ℂ) ∩ {w : ℂ | ‖w‖ < 2*ρ ∧ g w.re < w.im ∧ 0 < V.value w}
  have ho : IsOpen U := (pinDomain e).isOpen.inter ((isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt (hg.comp Complex.continuous_re) Complex.continuous_im).inter (isOpen_lt continuous_const V.continuous)))
  have hzU : z ∈ U := ⟨hz,hzne,hzg,hV⟩
  have H : WeakLap U V.value (fun _ => 1) := by
    intro φ hφ
    rw [V.equation.mono (show U ⊆ pinDomain e from inter_subset_left) φ hφ]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem ho.measurableSet,ae_restrict_of_ae V.positive_source,
      ae_restrict_of_ae (capSource_completion_ae (isOpen_below hg) hρ)] with x hx h1 h2
    have hc : x ∉ capCompletion (below g) (2*ρ) := fun h =>
      h.elim (fun h => hx.2.2.1.not_gt h) (fun h => hx.2.1.not_gt h)
    rw [h1 hx.2.2.2,h2,indicator_of_mem (show x ∈ (capCompletion (below g) (2*ρ))ᶜ from hc)]
  let q (w : ℂ) := (1/4:ℝ)*‖w‖^2
  have hq : ContDiff ℝ 2 q := contDiff_const.mul (contDiff_norm_sq ℝ)
  have he : Δ q = fun _ => 1 := by
    funext w
    change (Δ ((1/4:ℝ) • (fun x : ℂ => ‖x‖^2))) w = 1
    rw [laplacian_smul (1/4:ℝ) ((contDiff_norm_sq ℝ).contDiffAt (x := w) : ContDiffAt ℝ 2 _ w),
      laplacian_plane_norm_sq,smul_eq_mul]; norm_num
  have hQ := weakLap_of_contDiffAt ho.measurableSet (fun w _ => hq.contDiffAt (x := w))
  rw [he] at hQ
  have hW := H.sub hQ V.continuous.locallyIntegrable hq.continuous.locallyIntegrable
    continuous_const.locallyIntegrable continuous_const.locallyIntegrable
  have hW0 : WeakLap U (V.value-q) 0 := by simpa using hW
  have hh := harmonic_of_weakLap_zero ho (V.continuous.sub hq.continuous).continuousOn hW0 z hzU
  change HarmonicAt (V.value-q) z at hh
  have hAn : AnalyticAt ℝ q z := by
    have hid : AnalyticAt ℝ (fun w : ℂ => ‖w‖^2) z := by
      have hh : (fun w : ℂ => ‖w‖^2) = fun w => w.re*w.re+w.im*w.im := by
        ext w; rw [Complex.sq_norm,Complex.normSq_apply]
      rw [hh]
      exact ((Complex.reCLM.analyticAt _).mul (Complex.reCLM.analyticAt _)).add
        ((Complex.imCLM.analyticAt _).mul (Complex.imCLM.analyticAt _))
    exact analyticAt_const.mul hid
  have ha : AnalyticAt ℝ V.value z := by
    have h := (HarmonicAt.analyticAt hh).add hAn
    simpa only [Pi.sub_apply, sub_add_cancel] using h
  refine ⟨ha,?_⟩
  have H := hh.2.self_of_nhds
  change (Δ (V.value-q)) z = 0 at H
  rw [ha.contDiffAt.laplacian_sub hq.contDiffAt,he] at H
  linarith

end Muskat.Proof.DiskObstacle
