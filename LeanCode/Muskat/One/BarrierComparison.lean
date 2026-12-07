module

public import Muskat.One.PinRemoval
public import Muskat.One.Necessity
public import Muskat.Analysis.Scale

@[expose] public section

/-! # Comparison of the evolving potential with an unpinned disk barrier -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

/-- The load at the ray point bounds the entire physical comparison disk.
The semi-flow monotonicity cone leads from any point of the disk to a
uniform Harnack chain under that ray point. -/
theorem CornerChart.disk_witness_bound {S : OneFluid} {x₀ mL mR : ℝ} (C : CornerChart (S.f 0) x₀)
    (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ B > 0, ∃ Y > 0, ∀ {y : ℝ}, 0 < y → y ≤ Y → ∀ {t : ℝ}, 0 ≤ t →
      ∀ z ∈ closedBall (apex (S.f 0) x₀) (C.rayRadius y), witness S t z ≤ B*witness S t (pressureRay C.F y) := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨c,hc,Y,hY,hclear⟩ := C.ray_clearance hL.continuous hs
  let M := 2*((L:ℝ)+1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  obtain ⟨B,hB,H⟩ := uniform_vertical_harnack_chain hL hc hM
  refine ⟨B,hB,Y,hY,?_⟩
  intro y hy hyY t ht z hz
  let x := pressureRay C.F y
  let R := C.rayRadius y
  let a := apex (S.f 0) x₀
  have hr : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have he : ‖x-a‖ = R := by simp [a,R,CornerChart.rayRadius,C.tip,x,pressureRay]
  have hdist : ‖z-x‖ ≤ 2*R := by
    have H := norm_sub_le_norm_sub_add_norm_sub z a x
    rw [norm_sub_rev a x,he] at H
    linarith [mem_closedBall_iff_norm.mp hz]
  let e := z-sample x (M*R)
  have hcone : L*|e.re| ≤ e.im := by
    have h₁ := (Complex.abs_re_le_norm (z-x)).trans hdist
    have h₂ := (Complex.abs_im_le_norm (z-x)).trans hdist
    simp only [Complex.sub_re,Complex.sub_im] at h₁ h₂
    simp only [e,sample,Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,
      Complex.mul_I_im,Complex.ofReal_re]
    dsimp [M]
    nlinarith [mul_le_mul_of_nonneg_left h₁ L.coe_nonneg,(abs_le.mp h₂).1]
  have hdown := witness_cone_mono S hL ht e hcone (sample x (M*R))
  rw [show sample x (M*R) + e = z by dsimp [e]; abel] at hdown
  exact hdown.trans (H (witness S t) (witness_continuous S _) (witness_nonneg S t)
    (witness_harmonic_initial S ht) hr x (hclear y hy hyY))

/-- The area load of every completion containing the original graph domain
is at most that of the flow wherever the flow's rescaled potential is larger
than the nonnegative comparison obstacle. -/
theorem rescaled_flow_comparison (S : OneFluid) {t s R : ℝ} (ht : 0 < t) (hR : 0 < R) (c : ℂ)
    {D : Set ℂ} (hD : MeasurableSet D) (hbelow : below (rescaleGraph (S.f 0) c R) ⊆ D)
    (v : DiskObstacle (-1) s (capSource D hD))
    (hbd : ∀ z ∈ sphere (0:ℂ) 1, rescaleField (witness S t) c R z ≤ v.value z) :
    ∀ z ∈ ball (0:ℂ) 1, rescaleField (witness S t) c R z ≤ v.value z := by
  let w := rescaleField (witness S t) c R
  let U := ball (0:ℂ) 1
  let g := S.f 0
  let G := S.f t
  let source := (below G \ below g).indicator (fun _ => (1:ℝ)) ∘ scalePoint c R
  have hA := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet
  have hw : WeakLap univ w source :=
    ((weakLap_indicator_iff hA _).mpr (witness_spec S ht).2.2.2.1).rescale c hR
  have cscale : Continuous (scalePoint c R) := by unfold scalePoint; fun_prop
  have cw : Continuous w := ((witness_continuous S t).comp cscale).div_const (R^2)
  have cs : Measurable source := (measurable_const.indicator hA).comp
    cscale.measurable
  have hi : LocallyIntegrable source := by
    rw [locallyIntegrable_iff]
    intro K hK
    apply ((integrableOn_const (hK.measure_lt_top (μ := volume)).ne (C := (1:ℝ)))).mono' cs.aestronglyMeasurable
    filter_upwards with z
    dsimp [source]; by_cases hz : scalePoint c R z ∈ below G \ below g <;> simp [hz]
  let V := U ∩ {z | 0 < w z-v.value z}
  have ho : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const (cw.sub v.continuous))
  have hU₀ : U ⊆ pinDomain (-1) := fun z hz => ⟨by linarith [norm_nonneg z],
    (mem_ball_zero_iff.mp hz).trans (by norm_num)⟩
  have hpos : WeakSubharmonic V (w-v.value) := by
    apply weakSubharmonic_of_ordered_sources ho cw.continuousOn v.continuous.continuousOn (hw.mono (subset_univ _))
      (v.equation.mono (inter_subset_left.trans hU₀)) hi ((Lp.memLp v.source).locallyIntegrable (by norm_num))
    filter_upwards [self_mem_ae_restrict ho.measurableSet,ae_restrict_of_ae v.source_bounds,
      ae_restrict_of_ae (capSource_ae D hD)] with z hz hs hzD
    have hW : 0 < w z := lt_of_le_of_lt (v.bounds z).1 (sub_pos.mp hz.2)
    have hcurrent : scalePoint c R z ∈ below G :=
      (witness_pos_iff S ht _).mp ((div_pos_iff_of_pos_right (sq_pos_of_pos hR)).mp hW)
    apply hs.2.trans
    rw [hzD]
    by_cases h : scalePoint c R z ∈ below g
    · have hDz := hbelow ((below_rescaleGraph c hR z).mpr h)
      simp [source,hDz,h]
    · by_cases hD : z ∈ ball (0:ℂ) (5/2) \ D <;> simp [source,h,hcurrent,hD]
  have H := weak_bounded_comparison isOpen_ball isBounded_ball (cw.sub v.continuous).continuousOn
    hpos (fun z hz => sub_nonpos.mpr (hbd z (frontier_ball_subset_sphere hz)))
  exact fun z hz => sub_nonpos.mp (H z hz)

end Muskat.Proof
