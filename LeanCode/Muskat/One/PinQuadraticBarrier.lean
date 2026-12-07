module

public import Muskat.One.PinFunctionals
public import Muskat.One.PinnedCap
public import Muskat.One.PoissonRecovery
public import Muskat.One.Chart

@[expose] public section

/-! # Physical exterior comparison and the Poisson majorant for the pinned obstacle -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff Laplacian

namespace Muskat.Proof

/-- The selected obstacle is harmonic inside the initial domain away from its pin. -/
theorem pin_harmonic_in_fluid {D : Set ℂ} (hD : IsOpen D) {ρ e s : ℝ} (hρ : 2*ρ < 5/2)
    (v : DiskObstacle e s (capSource (capCompletion D (2*ρ)) (capCompletion_open hD _).measurableSet)) :
    HarmonicOnNhd v.value ((↑(pinDomain e) : Set ℂ) ∩ D) := by
  let U := (↑(pinDomain e) : Set ℂ) ∩ D
  have O : IsOpen U := (pinDomain e).isOpen.inter hD
  apply harmonic_of_weakLap_zero O v.continuous.continuousOn
  intro φ hφ
  rw [(v.equation.mono (show U ⊆ pinDomain e from inter_subset_left)) φ hφ]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (s := U) v.source_bounds,ae_restrict_of_ae (s := U) (capSource_completion_ae hD hρ),ae_restrict_mem O.measurableSet] with z hz hs hu
  have h : z ∉ (capCompletion D (2*ρ))ᶜ := fun h => h (Or.inl hu.2)
  rw [hs,indicator_of_notMem h] at hz
  rw [le_antisymm hz.2 hz.1]; rfl

/-- A quadratic physical barrier on the part of the small annulus outside the
initial domain. The hypothesis on the graph may be supplied by the trace part
on its inner image and by the absolute load bound on its outer image. -/
theorem pin_exterior_quadratic {g : ℝ → ℝ} (hg : Continuous g) {ρ e s q : ℝ}
    (hρ : 0 < ρ) (hr : ρ ≤ 1/2) (he : 0 < e) (heρ : e < ρ) (hq : 0 ≤ q) (hq1 : 4*q ≤ 1)
    (v : DiskObstacle e s (capSource (capCompletion (below g) (2*ρ)) (capCompletion_open (isOpen_below hg) _).measurableSet))
    (houter : s ≤ q*ρ^2) (hgraph : ∀ z : ℂ, z.im = g z.re → e ≤ ‖z‖ → ‖z‖ ≤ ρ → v.value z ≤ q*‖z‖^2)
    (z : ℂ) (hz : z ∉ below g) (hze : e < ‖z‖) (hzρ : ‖z‖ < ρ) : v.value z ≤ q*‖z‖^2 := by
  let O := {w : ℂ | g w.re < w.im ∧ e < ‖w‖ ∧ ‖w‖ < ρ}
  let p (z : ℂ) := q*‖z‖^2
  have hp : ContDiff ℝ 2 p := contDiff_const.mul (contDiff_norm_sq ℝ)
  have wq : WeakLap univ p (fun _ => 4*q) := by
    have H := weakLap_of_contDiffAt (U := univ) MeasurableSet.univ (fun _ _ => (contDiff_norm_sq ℝ (n := 2) (E := ℂ)).contDiffAt)
    rw [show Δ (fun w : ℂ => ‖w‖^2) = fun _ => 4 from funext laplacian_plane_norm_sq] at H
    change WeakLap univ (fun w : ℂ => q*‖w‖^2) _
    simpa [Pi.smul_def,mul_comm q] using H.smul q
  rcases (le_of_not_gt (show ¬z.im < g z.re from hz)).eq_or_lt with h | h
  · exact hgraph z h.symm hze.le hzρ.le
  have ho : IsOpen O := (isOpen_lt (hg.comp Complex.continuous_re) Complex.continuous_im).inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hcl : closure O ⊆ {w : ℂ | g w.re ≤ w.im ∧ e ≤ ‖w‖ ∧ ‖w‖ ≤ ρ} :=
    ((isClosed_le (hg.comp Complex.continuous_re) Complex.continuous_im).inter
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))).closure_subset_iff.mpr
        (fun w hw => ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩)
  let V := O ∩ {w | 0 < (v.value-p) w}
  have hv : IsOpen V := ho.inter (isOpen_lt continuous_const (v.continuous.sub hp.continuous))
  have hs : V ⊆ pinDomain e := fun w hw => ⟨hw.1.2.1,by linarith [hw.1.2.2]⟩
  have sub := weakSubharmonic_of_ordered_sources hv v.continuous.continuousOn hp.continuous.continuousOn
    (v.equation.mono hs) (wq.mono (subset_univ V)) ((Lp.memLp v.source).locallyIntegrable (by norm_num)) continuous_const.locallyIntegrable
    (by
      filter_upwards [ae_restrict_of_ae (s := V) v.positive_source,ae_restrict_of_ae (s := V)
        (capSource_completion_ae (isOpen_below hg) (show 2*ρ < 5/2 by linarith)),ae_restrict_mem hv.measurableSet] with w hw hb hwV
      have hh : w ∈ (capCompletion (below g) (2*ρ))ᶜ := by
        rintro (hid | hrw)
        · exact (show g w.re < w.im from hwV.1.1).not_gt hid
        · change 2*ρ < ‖w‖ at hrw
          linarith [hwV.1.2.2]
      have hp0 : 0 < v.value w := (mul_nonneg hq (sq_nonneg ‖w‖)).trans_lt (sub_pos.mp hwV.2)
      rw [hw hp0,hb,indicator_of_mem hh]; exact hq1)
  refine sub_nonpos.mp (weak_bounded_comparison ho (isBounded_ball.subset (fun w (hw : w ∈ O) => mem_ball_zero_iff.mpr hw.2.2))
    (v.continuous.sub hp.continuous).continuousOn sub ?_ z ⟨h,hze,hzρ⟩)
  intro w hw
  obtain ⟨hi,he',hr'⟩ := hcl (frontier_subset_closure hw)
  have hn := (ho.frontier_eq ▸ hw : w ∈ closure O \ O).2
  change v.value w - q*‖w‖^2 ≤ 0
  apply sub_nonpos.mpr
  rcases hi.eq_or_lt with hh | hh
  · exact hgraph w hh.symm he' hr'
  rcases he'.eq_or_lt with hh' | hh'
  · rw [v.boundary w (fun hm => (show e < ‖w‖ from hm.1).ne hh'),capLift_inner s (hr'.trans hr)]
    positivity
  · have eq := hr'.eq_of_not_lt (fun h => hn ⟨hh,hh',h⟩)
    rw [eq]; exact (v.bounds w).2.trans houter

/-- Pullback comparison on a fixed half-disk using the actual pinned load and
initial domain. The error on the semicircle is independent of the pin radius. -/
theorem pin_halfDisk_majorant {D : Set ℂ} (hD : IsOpen D) {ρ e s a : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ 1/2)
    (he : 0 < e) (heρ : e < ρ) (ha : 0 < a) {G : ℂ → ℂ} (cG : Continuous G)
    (hG : AnalyticOnNhd ℂ G {w | w.im < 0}) (hGD : MapsTo G {w | w.im < 0} D)
    (hsize : ∀ w : ℂ, w.im ≤ 0 → ‖w‖ ≤ 4*a → ‖G w‖ < ρ/4)
    (V : DiskObstacle e s (capSource (capCompletion D (2*ρ)) (capCompletion_open hD _).measurableSet))
    {w : ℂ} (hw : w.im < 0) (hn : ‖w‖ < a/4) :
    V.value (G w) ≤ halfPoisson (pinTrace a ha (fun u : ℝ => G u) V.value) w + (2*s/a)*(-w.im) := by
  let f := pinTrace a ha (fun u : ℝ => G u) V.value
  let v := V.value ∘ G
  have hs : 0 ≤ s := (V.bounds 0).1.trans (V.bounds 0).2
  have cf : Continuous f := (traceCutoff a ha).continuous.mul (V.continuous.comp (cG.comp Complex.continuous_ofReal))
  have hf (u : ℝ) : f u ∈ Icc 0 s := ⟨mul_nonneg (traceCutoff a ha).nonneg (V.bounds _).1,
    (mul_le_of_le_one_left (V.bounds _).1 (traceCutoff a ha).le_one).trans (V.bounds _).2⟩
  have hy : -w.im < a := by linarith [neg_abs_le w.im,w.abs_im_le_norm]
  have hh := halfDisk_poisson_upper (w := v) (k := f) (x := w.re) ha hs (V.continuous.comp cG) cf hf (fun z => (V.bounds _).2)
    (fun u hu => by
      have hdiff : |u-w.re| ≤ a := by simpa [← Complex.ofReal_sub] using hu
      have hval : |u| ≤ 2*a := by linarith [abs_sub_abs_le_abs_sub u w.re, w.abs_re_le_norm]
      change _ = traceCutoff a ha u * _
      rw [traceCutoff_one ha hval,one_mul]; rfl) (fun z hz hi hp => by
      have hnorm := norm_le_norm_sub_add z (w.re : ℂ)
      have hd := hsize z hi.le (by rw [Complex.norm_real,Real.norm_eq_abs] at hnorm; linarith [w.abs_re_le_norm])
      have hzD : G z ∈ D := hGD hi
      have hne : e < ‖G z‖ := by
        by_contra! h
        have hz' := V.boundary (G z) (fun m => (show e < ‖G z‖ from m.1).not_ge h)
        rw [capLift_inner s (h.trans (heρ.le.trans hr))] at hz'
        exact (show 0 < V.value (G z) from hp).ne' hz'
      exact harmonicAt_comp_analytic (pin_harmonic_in_fluid hD (by linarith) V (G z) ⟨⟨hne,by linarith⟩,hzD⟩) (hG _ hi))
      (neg_pos.mpr hw) hy
  simpa [v] using hh

end Muskat.Proof
