module

public import Muskat.One.DiskObstacle
public import Muskat.Analysis.Submean

@[expose] public section

/-! # Comparison and stability for disk obstacles -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

/-- Only the part where the two competitors cross is needed for comparison. -/
theorem weak_bounded_comparison {U : Set ℂ} (hU : IsOpen U) (hB : Bornology.IsBounded U)
    {w : ℂ → ℝ} (cw : ContinuousOn w (closure U))
    (sub : WeakSubharmonic (U ∩ {z | 0 < w z}) w)
    (bd : ∀ z ∈ frontier U, w z ≤ 0) : ∀ z ∈ U, w z ≤ 0 := by
  let V := U ∩ {z | 0 < w z}
  have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx => by
    have hc := (cw.mono subset_closure).continuousAt (hU.mem_nhds hx.1)
    exact inter_mem (hU.mem_nhds hx.1) (hc.eventually (Ioi_mem_nhds hx.2))
  have hVU : V ⊆ U := inter_subset_left
  have H := weak_bounded_maximum ho (hB.subset hVU) (cw.mono (closure_mono hVU)) sub (by
    intro z hz
    obtain ⟨hzcl,hznot⟩ := (ho.frontier_eq ▸ hz : z ∈ closure V \ V)
    by_cases hzU : z ∈ U
    · exact le_of_not_gt (fun hp => hznot ⟨hzU,hp⟩)
    · exact bd z (hU.frontier_eq ▸ ⟨closure_mono hVU hzcl,hzU⟩))
  exact fun z hz => le_of_not_gt (fun hp => hp.not_ge (H z ⟨hz,hp⟩))

/-- Subtracting a harmonic function preserves subharmonicity locally.
A harmonic barrier may have a singularity outside the comparison domain. -/
theorem weakSubharmonic_sub_harmonic {U : Set ℂ} (ho : IsOpen U) {w B : ℂ → ℝ}
    (hc : ContinuousOn w U) (hw : WeakSubharmonic U w) (hB : HarmonicOnNhd B U) :
    WeakSubharmonic U (w-B) := by
  intro φ hφ hn
  obtain ⟨hlc,hlk⟩ := test_laplacian_regular hφ
  have int {f : ℂ → ℝ} (cf : ContinuousOn f U) : IntegrableOn (fun z => f z*(Δ φ) z) U :=
    (integrable_mul_compact hlc hlk (fun z hz =>
      cf.continuousAt (ho.mem_nhds (hφ.2.2 (tsupport_laplacian_subset φ hz))))).integrableOn
  have H := weakLap_zero_of_harmonic ho hB φ hφ
  simp only [Pi.zero_apply,zero_mul,integral_zero] at H
  simp only [Pi.sub_apply,sub_mul,integral_sub (int hc) (int hB.continuousOn),H,sub_zero]
  exact hw φ hφ hn

/-- Compare two obstacles, allowing different pins and boundary heights,
on a common subdomain. A nonnegative harmonic function pays for any
difference of the prescribed boundary values. -/
theorem DiskObstacle.compare {e e' s s' : ℝ} {b : RealField} (v : DiskObstacle e s b)
    (w : DiskObstacle e' s' b) {U : Set ℂ} (ho : IsOpen U) (hB : Bornology.IsBounded U)
    (h₁ : U ⊆ pinDomain e) (h₂ : U ⊆ pinDomain e') {B : ℂ → ℝ}
    (cB : ContinuousOn B (closure U)) (har : HarmonicOnNhd B U) (hb : ∀ z ∈ U, 0 ≤ B z)
    (bd : ∀ z ∈ frontier U, v.value z ≤ w.value z + B z) :
    ∀ z ∈ U, v.value z ≤ w.value z + B z := by
  let f := v.value-w.value-B
  have cf : ContinuousOn f (closure U) := (v.continuous.sub w.continuous).continuousOn.sub cB
  have H := weak_bounded_comparison ho hB cf (by
    let V := U ∩ {z | 0 < f z}
    have hVU : V ⊆ U := inter_subset_left
    have hopen : IsOpen V := isOpen_iff_mem_nhds.mpr fun x hx => by
      exact inter_mem (ho.mem_nhds hx.1) (((cf.mono subset_closure).continuousAt
        (ho.mem_nhds hx.1)).eventually (Ioi_mem_nhds hx.2))
    apply weakSubharmonic_sub_harmonic hopen (v.continuous.sub w.continuous).continuousOn _ (har.mono hVU)
    apply weakSubharmonic_of_ordered_sources hopen v.continuous.continuousOn w.continuous.continuousOn
      (v.equation.mono (hVU.trans h₁)) (w.equation.mono (hVU.trans h₂))
      ((Lp.memLp v.source).locallyIntegrable (by norm_num)) ((Lp.memLp w.source).locallyIntegrable (by norm_num))
    filter_upwards [self_mem_ae_restrict hopen.measurableSet,ae_restrict_of_ae v.positive_source,
      ae_restrict_of_ae w.source_bounds] with z hz hv hw
    have hpos := hz.2
    change 0 < v.value z - w.value z - B z at hpos
    exact (hw.2.trans_eq (hv (by linarith [(w.bounds z).1,hb z hz.1])).symm)) (by
    intro z hz; change v.value z-w.value z-B z ≤ 0; linarith [bd z hz])
  intro z hz
  have Q := H z hz
  change v.value z-w.value z-B z ≤ 0 at Q
  linarith

theorem DiskObstacle.load_change {e s t : ℝ} {b : RealField} ( _hs : 0 ≤ s) (_ht : 0 ≤ t)
    (v : DiskObstacle e s b) (w : DiskObstacle e t b) (z : ℂ) : |v.value z-w.value z| ≤ |s-t| := by
  have cap (r : ℝ) (x : ℂ) : capLift r x = r * capLift 1 x := by simp [capLift]; ring
  have bound (z : ℂ) : |capLift s z-capLift t z| ≤ |s-t| := by
    rw [cap s,cap t,← sub_mul,abs_mul,abs_of_nonneg (capLift_range zero_le_one z).1]
    exact mul_le_of_le_one_right (abs_nonneg _) (capLift_range zero_le_one z).2
  by_cases hz : z ∈ pinDomain e
  · have cmp {s₁ s₂ : ℝ} (a : DiskObstacle e s₁ b) (v' : DiskObstacle e s₂ b)
        (H : ∀ x, capLift s₁ x ≤ capLift s₂ x + |s-t|) : a.value z ≤ v'.value z + |s-t| :=
      a.compare v' (pinDomain e).isOpen
        ((pinDomain_compact e).isBounded.subset subset_closure) Subset.rfl Subset.rfl
        continuousOn_const (harmonicOnNhd_const _) (fun _ _ => abs_nonneg _) (fun x hx => by
          have ho := ((pinDomain e).isOpen.frontier_eq ▸ hx : x ∈ closure (↑(pinDomain e) : Set ℂ) \ ↑(pinDomain e)).2
          rw [a.boundary x ho,v'.boundary x ho]; exact H x) z hz
    exact abs_le.mpr ⟨by linarith [cmp w v (fun x => by linarith [(abs_le.mp (bound x)).1])],
      by linarith [cmp v w (fun x => by linarith [(abs_le.mp (bound x)).2])]⟩
  · rw [v.boundary z hz,w.boundary z hz]; exact bound z

end Muskat.Proof
