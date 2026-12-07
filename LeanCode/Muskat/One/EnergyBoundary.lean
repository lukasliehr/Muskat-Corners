import Muskat.One.WeakEnergyMaximum
import Muskat.One.ObstacleEquation
import Muskat.Analysis.WeakAlgebra

/-! # Harmonic comparison using only the Dirichlet lift on the boundary -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian Manifold
namespace Muskat.Proof

private abbrev GlobalTest := 𝓓((⊤ : Opens ℂ),ℝ)

/-- Localize the difference of the boundary data and a smooth majorant.
The strict boundary gap gives the positive part compact support in U. -/
private theorem comparison_lift {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V) (hK : IsCompact (closure U))
    (hUV : closure U ⊆ V) (l : GlobalTest) {B : ℂ → ℝ} (hB : ContDiffOn ℝ ∞ B V)
    (hbd : ∀ z ∈ frontier U, l z < B z) :
    ∃ k : GlobalTest, EqOn k ((l : ℂ → ℝ)-B) U ∧ tsupport (transitionPrimitive ∘ k) ⊆ U := by
  let W := V ∩ {z | l z < B z}
  have hw : IsOpen W := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have H := (l.continuous.continuousAt.eventually_lt (hB.continuousOn.continuousAt (hV.mem_nhds hx.1)) hx.2)
    exact inter_mem (hV.mem_nhds hx.1) H
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball (0:ℂ)
  let N := (U ∪ W) ∩ ball 0 R
  have hn : IsOpen N := (hU.union hw).inter isOpen_ball
  have hKN : closure U ⊆ N := by
    intro x hx
    refine ⟨?_,hR hx⟩
    by_cases h : x ∈ U
    · exact Or.inl h
    · exact Or.inr ⟨hUV hx,hbd x ⟨hx,fun hi => h (interior_subset hi)⟩⟩
  have hdis : Disjoint Nᶜ (closure U) := disjoint_left.mpr fun _ h h' => h (hKN h')
  obtain ⟨χ,h₀,h₁,hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ,ℂ)
    (n := (⊤ : ℕ∞)) hn.isClosed_compl isClosed_closure hdis
  have hχs : ContDiff ℝ ∞ (χ : ℂ → ℝ) := contMDiff_iff_contDiff.mp χ.contMDiff
  have hχ0 {x : ℂ} (hx : x ∉ N) : (χ : ℂ → ℝ) =ᶠ[𝓝 x] 0 := h₀.filter_mono (nhds_le_nhdsSet hx)
  let a := fun x : ℂ => χ x * (l x-B x)
  have hc : ContDiff ℝ ∞ a := by
    apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ N
    · have hVx : x ∈ V := hx.1.elim (fun h => hUV (subset_closure h)) (fun h => h.1)
      exact hχs.contDiffAt.mul (l.contDiff.contDiffAt.sub ((hB x hVx).contDiffAt (hV.mem_nhds hVx)))
    · apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hχ0 hx] with z hz
      change χ z * (l z-B z) = 0
      exact mul_eq_zero_of_left (show χ z = 0 from hz) _
  have hs : tsupport a ⊆ closedBall 0 R := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    by_contra hn
    have hn' : z ∉ N := fun h => hn (ball_subset_closedBall h.2)
    exact hz (mul_eq_zero_of_left (show χ z = 0 from (hχ0 hn').eq_of_nhds) _)
  let k : GlobalTest := ⟨a,hc,(isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs,subset_univ _⟩
  refine ⟨k,?_,?_⟩
  · intro z hz
    change χ z * (l z-B z) = l z-B z
    rw [h₁.self_of_nhdsSet z (subset_closure hz),one_mul]
  · intro z hz
    by_contra hnU
    apply (notMem_tsupport_iff_eventuallyEq.mpr ?_) hz
    by_cases hn : z ∈ N
    · obtain hwz : z ∈ W := hn.1.resolve_left hnU
      filter_upwards [hw.mem_nhds hwz] with x hx
      change transitionPrimitive (χ x*(l x-B x)) = 0
      exact transitionPrimitive_zero (mul_nonpos_of_nonneg_of_nonpos (hχ x).1 (sub_nonpos.mpr hx.2.le))
    · filter_upwards [hχ0 hn] with x hx
      change transitionPrimitive (χ x*(l x-B x)) = 0
      rw [show χ x=0 from hx,zero_mul,transitionPrimitive_zero le_rfl]

/-- Comparison with a majorant smooth on a neighborhood of the closed
domain. Boundary values are those of the affine lift and may be used
before a classical boundary trace has been constructed. -/
theorem affine_comparison_strict {U : Opens ℂ} (hK : IsCompact (closure (↑U : Set ℂ)))
    {V : Set ℂ} (hV : IsOpen V) (hUV : closure (↑U : Set ℂ) ⊆ V) (l : GlobalTest)
    {w : EnergyPair} (hw : w ∈ affineEnergy U (testJet ⊤ l)) {u B : ℂ → ℝ}
    (hu : u =ᵐ[volume] w.1) (cu : ContinuousOn u U) (cB : ContDiffOn ℝ ∞ B V)
    (hbd : ∀ z ∈ frontier (↑U : Set ℂ), l z < B z) (hs : WeakSubharmonic U (u-B)) :
    ∀ x ∈ U, u x ≤ B x := by
  obtain ⟨k,hk,hks⟩ := comparison_lift U.isOpen hV hK hUV l cB hbd
  let q := w-testJet ⊤ l+testJet ⊤ k
  have hq : q ∈ affineEnergy U (testJet ⊤ k) := by simpa [affineEnergy,q] using hw
  have hglobal : q ∈ dirichletSpace ⊤ := (dirichletSpace ⊤).add_mem
    (dirichletSpace_mono (le_top (a := U)) hw) (testJet_mem_dirichletSpace k)
  have hval (g : GlobalTest) : ⇑(testJet ⊤ g).1 =ᵐ[volume] g :=
    (g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport).coeFn_toLp
  have he : ⇑q.1 =ᵐ[volume.restrict (↑U : Set ℂ)] (u-B) := by
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (w.1-(testJet ⊤ l).1) (testJet ⊤ k).1),
      ae_restrict_of_ae (Lp.coeFn_sub w.1 (testJet ⊤ l).1),ae_restrict_of_ae (hval l),
      ae_restrict_of_ae (hval k),ae_restrict_of_ae hu,self_mem_ae_restrict U.isOpen.measurableSet]
      with z h₁ h₂ h₃ h₄ h₅ hz
    change (w.1-(testJet ⊤ l).1+(testJet ⊤ k).1) z = u z-B z
    simp only [h₁,h₂,Pi.add_apply,Pi.sub_apply,h₃,h₄,← h₅,hk hz]
    change u z-l z+(l z-B z) = _
    ring
  have hsign := affine_weak_maximum hK subset_closure k hks hq (by
    intro φ hpos
    have hφ : IsTestOn (↑U) (φ : ℂ → ℝ) := ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩
    have H := hs φ hφ hpos
    have eq : (∫ z in U, (u-B) z*(Δ (φ : ℂ → ℝ)) z) = ∫ z in U, q.1 z*(Δ (φ : ℂ → ℝ)) z :=
      integral_congr_ae (he.mono fun _ hx => congrArg (· * _) hx.symm)
    rw [eq,setIntegral_mul_test ((tsupport_laplacian_subset _).trans φ.tsupport_subset),weak_laplacian_pair φ hglobal] at H
    exact neg_nonneg.mp H)
  have cuB := cu.sub (cB.continuousOn.mono (subset_closure.trans hUV))
  have eq : (fun z => max ((u-B) z) 0) =ᵐ[volume.restrict (↑U : Set ℂ)] (fun _ => 0) := by
    filter_upwards [he,ae_restrict_of_ae ((Lp.coeFn_le _ _).mpr hsign),
      ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure ℂ))] with z hh h₁ h₂
    exact max_eq_right (hh ▸ (h₁.trans_eq h₂))
  have EQ := Measure.eqOn_open_of_ae_eq eq U.isOpen (cuB.sup continuousOn_const) continuousOn_const
  intro x hx
  exact sub_nonpos.mp (max_eq_right_iff.mp (EQ hx))

/-- Constant shifts preserve distributional subharmonicity on an open set. -/
theorem weakSubharmonic_sub_const {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℝ}
    (cf : ContinuousOn f U) (hf : WeakSubharmonic U f) (a : ℝ) :
    WeakSubharmonic U (fun x => f x-a) := by
  intro φ hφ hn
  obtain ⟨hlc,hlk⟩ := test_laplacian_regular hφ
  have hi := integrable_mul_compact (u := f) hlc hlk (fun z hz =>
    cf.continuousAt (hU.mem_nhds (hφ.2.2 (tsupport_laplacian_subset φ hz))))
  have H := weakLap_zero_of_harmonic hU (harmonicOnNhd_const a) φ hφ
  have hi' : Integrable (fun z : ℂ => a * (Δ φ) z) volume :=
    (hlc.integrable_of_hasCompactSupport hlk).const_mul a
  simp only [Pi.zero_apply,zero_mul,integral_zero] at H
  simp only [sub_mul,integral_sub hi.integrableOn hi'.integrableOn,H,sub_zero]
  exact hf φ hφ hn

theorem affine_comparison {U : Opens ℂ} (hK : IsCompact (closure (↑U : Set ℂ)))
    {V : Set ℂ} (hV : IsOpen V) (hUV : closure (↑U : Set ℂ) ⊆ V) (l : GlobalTest)
    {w : EnergyPair} (hw : w ∈ affineEnergy U (testJet ⊤ l)) {u B : ℂ → ℝ}
    (hu : u =ᵐ[volume] w.1) (cu : ContinuousOn u U) (cB : ContDiffOn ℝ ∞ B V)
    (hbd : ∀ z ∈ frontier (↑U : Set ℂ), l z ≤ B z) (hs : WeakSubharmonic U (u-B)) :
    ∀ x ∈ U, u x ≤ B x := by
  intro x hx
  by_contra! h
  let a := (u x-B x)/2
  have ha : 0 < a := half_pos (sub_pos.mpr h)
  have he : u-(fun z => B z+a) = fun z => (u-B) z-a := by
    funext z; change u z-(B z+a) = u z-B z-a; ring
  have H := affine_comparison_strict hK hV hUV l hw hu cu (cB.add contDiffOn_const)
    (fun z hz => lt_of_le_of_lt (hbd z hz) (lt_add_of_pos_right _ ha))
    (he ▸ weakSubharmonic_sub_const U.isOpen (cu.sub (cB.continuousOn.mono (subset_closure.trans hUV))) hs a)
    x hx
  change u x ≤ B x+a at H
  dsimp [a] at H
  linarith

end Muskat.Proof
