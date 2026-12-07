module

public import Muskat.One.AnnularCap
public import Muskat.Analysis.GreenIdentity
public import Muskat.Analysis.Comparison
public import Muskat.Analysis.WeakAlgebra

@[expose] public section

/-! Quadratic nondegeneracy and localization of the exterior obstacle positivity set. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal Laplacian

namespace Muskat.Proof

theorem laplacian_plane_norm_sq (z : ℂ) : (Δ (fun w : ℂ => ‖w‖^2)) z = 4 := by
  have E : fderiv ℝ (fun w : ℂ => ‖w‖^2) = fun w => 2 • innerSL ℝ w :=
    funext fderiv_norm_sq_apply
  have H := ((innerSL ℝ (E := ℂ)).hasFDerivAt (x := z)).const_smul (2 : ℝ)
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,E,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have HD := H.fderiv
  simp only [two_smul,Pi.add_def] at HD
  simp only [two_smul]
  rw [HD]
  change inner ℝ (1:ℂ) 1 + inner ℝ (1:ℂ) 1 + (inner ℝ Complex.I Complex.I + inner ℝ Complex.I Complex.I) = 4
  norm_num [real_inner_self_eq_norm_sq]

/-- Every positive center forces quadratic growth somewhere on the sphere when
the source equals one on the positive part of the disk. -/
theorem exterior_nondegeneracy {u : ℂ → ℝ} (hc : Continuous u) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : 0 < u c)
    (hu : WeakLap (ball c r ∩ {z | 0 < u z}) u (fun _ => 1)) :
    ∃ z ∈ sphere c r, r^2/4 < u z := by
  let q (z : ℂ) := (1/4:ℝ)*‖c-z‖^2
  have hq : ContDiff ℝ 2 q := contDiff_const.mul ((contDiff_norm_sq ℝ).comp
    (contDiff_const.sub contDiff_id))
  have hlap : Δ q = fun _ : ℂ => (1:ℝ) := by
    funext z
    have H := laplacian_smul (1/4:ℝ)
      ((contDiff_norm_sq ℝ).comp (contDiff_const.sub contDiff_id) : ContDiff ℝ 2 (fun z : ℂ => ‖c-z‖^2)).contDiffAt (x := z)
    change (Δ ((1/4:ℝ) • (fun w : ℂ => ‖c-w‖^2))) z = _
    simp only [Function.comp_def] at H
    rw [H,laplacian_const_sub_comp (contDiff_norm_sq ℝ),laplacian_plane_norm_sq,smul_eq_mul]
    norm_num
  let U := ball c r ∩ {z | q z < u z}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_lt hq.continuous hc)
  have hcU : c ∈ U := ⟨mem_ball_self hr, by simpa [q] using hz⟩
  have ht : U ⊆ ball c r ∩ {z | 0 < u z} := fun w hw =>
    ⟨hw.1,(show 0 ≤ q w by unfold q; positivity).trans_lt hw.2⟩
  have hqW := weakLap_of_contDiffAt hU.measurableSet (fun z _ => hq.contDiffAt (x := z))
  rw [hlap] at hqW
  have hD := (hu.mono ht).sub hqW hc.locallyIntegrable hq.continuous.locallyIntegrable
    continuous_const.locallyIntegrable continuous_const.locallyIntegrable
  have hs : WeakSubharmonic U (u-q) := hD.subharmonic (Eventually.of_forall (fun _ => by simp))
  by_contra! hnone
  have H := weak_bounded_maximum hU (isBounded_ball.subset inter_subset_left) (hc.sub hq.continuous).continuousOn
    hs (fun z hfr => ?_) c hcU
  · have hh : u c ≤ q c := sub_nonpos.mp H
    simpa [q, not_le.mpr hz] using hh
  · apply sub_nonpos.mpr
    by_cases h : z ∈ ball c r
    · exact le_of_not_gt (fun he => (hU.frontier_eq ▸ hfr : z ∈ closure U \ U).2 ⟨h,he⟩)
    · have hcl := (closure_mono (inter_subset_left : U ⊆ ball c r)) (frontier_subset_closure hfr)
      have hd := le_antisymm (closure_ball_subset_closedBall hcl) (le_of_not_gt (show ¬ dist z c < r from h))
      exact (hnone z (mem_sphere.mpr hd)).trans_eq (by simp [q,← dist_eq_norm,dist_comm c z,hd]; ring)

theorem pinned_exterior_collar_uniform (L : ℝ≥0) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {g : ℝ → ℝ}, LipschitzWith L g → ∀ {ρ pin s : ℝ}, 0 < ρ → 0 ≤ pin → 2*ρ < 5/2 → s ≤ δ*ρ^2/4 →
      ∀ {V h : ℂ → ℝ}, Continuous V → (∀ z, ‖z‖ ≤ pin → V z = 0) → (∀ z, V z ≤ s) →
      (∀ z, pin < ‖z‖ → ‖z‖ < ρ → V z ≤ δ*‖z‖^2) →
      WeakLap {z : ℂ | pin < ‖z‖ ∧ ‖z‖ < 5/2} V h →
      (∀ᵐ z : ℂ, 0 < V z → h z = (capCompletion (below g) (2*ρ))ᶜ.indicator (fun _ => (1:ℝ)) z) →
      ∀ q : ℂ, ‖q‖ < ρ → 0 < V q → q.im-g q.re < η*‖q‖ := by
  let a := min (1/4) (η/(2*(1+(L:ℝ))))
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha' : a ≤ 1/4 := min_le_left _ _
  have hslope : (1+(L:ℝ))*a ≤ η/2 := by
    have H := (le_div_iff₀ (show 0 < 2*(1+(L:ℝ)) by positivity)).mp
      (show a ≤ η/(2*(1+(L:ℝ))) from min_le_right _ _)
    linarith
  let δ := a^2/32
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ,hδ,?_⟩
  intro g hg ρ e s hρ he hρ' hsmall V h hc hpin hVs hTheta hweak heq q hq hpos
  have heq' : e < ‖q‖ := lt_of_not_ge (fun h => hpos.ne' (hpin q h))
  have hq0 := he.trans_lt heq'
  by_contra! hgap
  let r := a*‖q‖
  have hr : 0 < r := mul_pos ha hq0
  have hrle : r ≤ ‖q‖/4 := by dsimp [r]; nlinarith [mul_le_mul_of_nonneg_right ha' hq0.le]
  have hnorm (w : ℂ) (hw : w ∈ closedBall q r) : ‖w‖ ≤ (1+a)*‖q‖ := by
    have H := norm_sub_norm_le w q
    have hr' := mem_closedBall_iff_norm.mp hw
    change ‖w-q‖ ≤ a*‖q‖ at hr'
    linarith
  have hU (w : ℂ) (hw : w ∈ closedBall q r) : ‖w‖ < 2*ρ := by
    have H := hnorm w hw
    linarith [hrle, show r = a*‖q‖ from rfl, mul_le_mul_of_nonneg_right ha' hq0.le]
  have hD (w : ℂ) (hw : w ∈ closedBall q r) : w ∉ below g := by
    have hdist := mem_closedBall_iff_norm.mp hw
    have hI := (Complex.abs_im_le_norm (w-q)).trans hdist
    have hR := (Complex.abs_re_le_norm (w-q)).trans hdist
    rw [Complex.sub_im] at hI
    rw [Complex.sub_re] at hR
    have H := hg.dist_le_mul w.re q.re
    simp only [Real.dist_eq] at H
    change ¬ w.im < g w.re
    dsimp [r] at hI hR
    nlinarith [(abs_le.mp hI).1, (le_abs_self _).trans H, mul_le_mul_of_nonneg_left hR L.coe_nonneg,
      mul_le_mul_of_nonneg_right hslope hq0.le,mul_pos hη hq0]
  let U := ball q r ∩ {z | 0 < V z}
  have hsub : U ⊆ {z : ℂ | e < ‖z‖ ∧ ‖z‖ < 5/2} := fun w hw =>
    ⟨lt_of_not_ge (fun H => hw.2.ne' (hpin w H)), (hU _ (ball_subset_closedBall hw.1)).trans hρ'⟩
  have hu : WeakLap U V (fun _ => 1) := by
    intro φ hφ
    rw [(hweak.mono hsub) φ hφ]
    apply integral_congr_ae
    have hUm : MeasurableSet U := isOpen_ball.measurableSet.inter (isOpen_lt continuous_const hc).measurableSet
    filter_upwards [ae_restrict_mem hUm,ae_restrict_of_ae heq] with w hw hew
    have hw' := ball_subset_closedBall hw.1
    have hnot : w ∉ capCompletion (below g) (2*ρ) := fun h =>
      h.elim (hD _ hw') (fun hh => (hU _ hw').not_gt hh)
    rw [hew hw.2,indicator_of_mem (show w ∈ (capCompletion (below g) (2*ρ))ᶜ from hnot)]
  obtain ⟨w, hw, hlarge⟩ := exterior_nondegeneracy hc hr hpos hu
  have hwc := sphere_subset_closedBall hw
  have hbase : V w ≤ δ*(2*‖q‖)^2 := by
    by_cases hwp : ‖w‖ ≤ e
    · rw [hpin _ hwp]; positivity
    by_cases hwr : ‖w‖ < ρ
    · apply (hTheta w (lt_of_not_ge hwp) hwr).trans
      apply mul_le_mul_of_nonneg_left _ hδ.le
      apply (sq_le_sq₀ (norm_nonneg w) (by positivity)).mpr
      nlinarith [hnorm w hwc,mul_le_mul_of_nonneg_right ha' hq0.le]
    · apply (hVs w).trans (hsmall.trans _)
      have hh : ρ ≤ 2*‖q‖ := by nlinarith [le_of_not_gt hwr,hnorm w hwc,mul_le_mul_of_nonneg_right ha' hq0.le]
      have hsq := (sq_le_sq₀ hρ.le (show 0 ≤ 2*‖q‖ by positivity)).mpr hh
      nlinarith [mul_le_mul_of_nonneg_left hsq hδ.le,mul_nonneg hδ.le (sq_nonneg (2*‖q‖))]
  dsimp only [r] at hlarge
  dsimp only [δ] at hbase
  nlinarith [mul_pos (sq_pos_of_pos ha) (sq_pos_of_pos hq0)]

theorem pinned_exterior_collar {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ {ρ pin s : ℝ}, 0 < ρ → 0 ≤ pin → 2*ρ < 5/2 → s ≤ δ*ρ^2/4 →
      ∀ {V h : ℂ → ℝ}, Continuous V → (∀ z, ‖z‖ ≤ pin → V z = 0) → (∀ z, V z ≤ s) →
      (∀ z, pin < ‖z‖ → ‖z‖ < ρ → V z ≤ δ*‖z‖^2) →
      WeakLap {z : ℂ | pin < ‖z‖ ∧ ‖z‖ < 5/2} V h →
      (∀ᵐ z : ℂ, 0 < V z → h z = (capCompletion (below g) (2*ρ))ᶜ.indicator (fun _ => (1:ℝ)) z) →
      ∀ q : ℂ, ‖q‖ < ρ → 0 < V q → q.im-g q.re < η*‖q‖ := by
  obtain ⟨δ,hδ,H⟩ := pinned_exterior_collar_uniform L hη
  exact ⟨δ,hδ,fun hρ he hρ' => H hg hρ he hρ'⟩

end Muskat.Proof
