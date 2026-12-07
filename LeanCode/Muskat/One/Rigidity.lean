module

public import Muskat.One.TerminalFlanks
public import Muskat.One.TerminalNonzero
public import Muskat.One.WaitingAngle
public import Muskat.One.SmallSecants

@[expose] public section

/-! # Tangent rigidity up to and at release -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

theorem small_of_same_tangent (S : Muskat.OneFluid) {t x : ℝ} (hpin : S.f t x = S.f 0 x)
    {g : ℝ → ℝ} (hi : TendstoLocallyUniformly (fun r => rescaleGraph (S.f 0) (apex (S.f 0) x) r) g (𝓝[>] 0))
    (hc : TendstoLocallyUniformly (fun r => rescaleGraph (S.f t) (apex (S.f 0) x) r) g (𝓝[>] 0)) :
    SmallDisplacement S x {t} := by
  have H (e : ℝ) : Tendsto (fun r => (S.f t (x+r*e)-S.f 0 (x+r*e))/r) (𝓝[>] 0) (𝓝 0) := by
    have H₁ := (tendstoLocallyUniformlyOn_univ.mpr hc).tendsto_at (mem_univ e)
    have H₂ := (tendstoLocallyUniformlyOn_univ.mpr hi).tendsto_at (mem_univ e)
    simpa [rescaleGraph,apex,← sub_div] using H₁.sub H₂
  intro ε hε
  have both := (Metric.tendsto_nhds.mp (H 1) ε hε).and (Metric.tendsto_nhds.mp (H (-1)) ε hε)
  obtain ⟨δ,hδ,hd⟩ := Metric.nhdsWithin_basis_ball.mem_iff.mp both
  refine ⟨δ,hδ,fun y hy v hv => ?_⟩
  have heq : v = t := hv
  subst v
  rcases eq_or_ne y x with rfl | hn
  · simp [hpin]
  let r := |y-x|
  have hr : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hn)
  have h := hd (show r ∈ ball (0:ℝ) δ ∩ Ioi 0 from ⟨by simpa [mem_ball,abs_of_pos hr] using hy,hr⟩)
  have bound (e : ℝ) (he : y = x+r*e) (H : dist ((S.f t (x+r*e)-S.f 0 (x+r*e))/r) 0 < ε) :
      |S.f t y - S.f 0 y| ≤ ε*r := by
    rw [← he,Real.dist_eq,sub_zero,abs_div,abs_of_pos hr,div_lt_iff₀ hr] at H
    exact H.le
  rcases lt_or_gt_of_ne hn with hneg | hpos
  · apply bound (-1) _ h.2
    dsimp [r]; rw [abs_of_neg (sub_neg.mpr hneg)]; ring
  · apply bound 1 _ h.1
    dsimp [r]; rw [abs_of_pos (sub_pos.mpr hpos)]; ring

theorem initial_limit_filter {g : ℝ → ℝ} {x s t : ℝ} (cg : Continuous g) (hs : InitialSides g x s t) :
    TendstoLocallyUniformly (fun r => rescaleGraph g (apex g x) r) (tangentGraph s t) (𝓝[>] 0) := by
  let r (y : ℝ) := if 0 < y then y else 1
  have he : r =ᶠ[𝓝[>] 0] id := by filter_upwards [self_mem_nhdsWithin] with y hy using if_pos (show 0 < y from hy)
  have h := initial_tangent_limit cg hs (r := r) (fun y => by dsimp [r]; split <;> positivity)
    ((tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).congr' he.symm)
  apply h.congr_inseparable
  filter_upwards [he] with y hy z using Inseparable.of_eq (by rw [hy,id_eq])

/-- The complete tangent rigidity statement from the upstream static contact
estimate at the supplied pressure coordinate. -/
theorem tangent_rigidity_of_contact_estimate (S : Muskat.OneFluid) {x mL mR : ℝ} (C : CornerChart (S.f 0) x)
    (hC : IsPressureCoordinate S x C.F) (E : ContactEstimate S x C.F)
    (hs : InitialSides (S.f 0) x mL mR) (hc : mL ≠ mR) (hT : 0 < S.releaseTime x) :
    let T := S.releaseTime x
    (∀ t ∈ Ico 0 T, SlopesApproach S.f (Icc 0 t) (𝓝[<] x) mL ∧ SlopesApproach S.f (Icc 0 t) (𝓝[>] x) mR) ∧
    (let l := -1/mR
     let r := -1/mL
     SlopesApproach S.f {T} (𝓝[<] x) l ∧ SlopesApproach S.f {T} (𝓝[>] x) r ∧
       opening l r = π-opening mL mR ∧ bisector l r = bisector mL mR) ∧
    (∀ t > T, AnalyticAt ℝ (S.f t) x) := by
  intro T
  have hwait := waiting_opening S hs hT
  obtain ⟨hpos,hneg,hop,hbis⟩ := terminal_angles hwait
  have hpin : S.f T x = S.f 0 x := (release_interval S hT.le (x := x)).1.mp le_rfl
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨Q,hI,h0,hom,hfree,hfield,_⟩ := unique_contact_blowup S hL hT hpin hs
  have initial := initial_limit_filter hL.continuous hs
  refine ⟨fun t ht => ?_,?_,fun t ht => analytic_after_release S ht⟩
  · apply uniform_flanks S hs (fun _ h => h.1)
    exact small_secants_of_finite_load S hs hT hC ht ((E.preterminal_finite C hC hs hT t ht).ne)
  · have arL : arctan (-1/mR) = π/2 + arctan mR := by
      rw [neg_div,one_div,arctan_neg,arctan_inv_of_neg hneg]; ring
    have arR : arctan (-1/mL) = arctan mL - π/2 := by
      rw [neg_div,one_div,arctan_neg,arctan_inv_of_pos hpos]; ring
    rcases hwait.lt_or_eq with hacute | hright
    · have hNZ := acute_terminal_nonzero C hC E hs hT hacute hfield
      rw [cone_slopes Q hom hNZ hc hI h0] at hfree
      have hangle : π+arctan mR-arctan mL < π/2 := hacute
      exact ⟨slope_of_released_cone S hL hT true initial hfree (arctan_lt_arctan_iff.mp (by linarith)),
        slope_of_released_cone S hL hT false initial hfree (arctan_lt_arctan_iff.mp (by linarith)),hop,hbis⟩
    · have hangle : π+arctan mR-arctan mL = π/2 := hright
      have eqL : -1/mR = mL := arctan_strictMono.injective (by linarith)
      have eqR : -1/mL = mR := arctan_strictMono.injective (by linarith)
      have current : Q.current = tangentGraph mL mR := by
        by_cases h : Q.u = 0
        · have H := Q.reconstruction
          rw [h] at H
          simp only [Pi.zero_apply,lt_self_iff_false,setOf_false,union_empty] at H
          rw [← hI]
          funext y
          exact le_antisymm (le_of_not_gt fun h => (lt_irrefl (Q.initial y))
            ((Set.ext_iff.mp H (apex Q.initial y)).mp h)) (Q.nested y)
        · simpa only [eqL,eqR] using cone_slopes Q hom h hc hI h0
      rw [current] at hfree
      obtain ⟨h1,h2⟩ := uniform_flanks S hs (J := {T}) (fun s hs => (show s = T from hs) ▸ hT.le)
        (small_of_same_tangent S hpin initial hfree)
      exact ⟨eqL ▸ h1,eqR ▸ h2,hop,hbis⟩

end Muskat.Proof
