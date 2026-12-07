module

public import Muskat.Analysis.SectionEnergy
public import Muskat.One.PinLipschitz
public import Muskat.One.VerticalLift
public import Muskat.One.TraceCost

@[expose] public section

/-! Physical vertical sections of the pinned exterior obstacle and their chart weights. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof

theorem at_zero_gradientPair {V : ℂ → ℝ} (hn : ∀ z, 0 ≤ V z) {z : ℂ} (hz : V z = 0) :
    gradientPair V V z = 0 := by
  have hm : IsLocalMin V z := Eventually.of_forall (fun w => hz ▸ hn w)
  simp [gradientPair,spatialD,hm.fderiv_eq_zero]

theorem pinned_vertical_section {e s δ : ℝ} (he : e ∈ Ioo (0:ℝ) (1/64))
    (hδ : δ ≤ 1) {b : RealField} (V : DiskObstacle e s b) (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1)
    (H : ∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2)
    {G : ℝ → ℝ} (hfar : ∀ q : ℂ, ‖q‖ < 1/16 → 0 < V.value q → q.im-G q.re < (1/8)*‖q‖)
    {p : ℂ} (hp : 0 < ‖p‖) (hpr : ‖p‖ < 1/64) (hgraph : p.im = G p.re) :
    ENNReal.ofReal ((V.value p)^(3/2:ℝ)) ≤
      ∫⁻ t in Ioo (0:ℝ) (‖p‖/4), ENNReal.ofReal
        (gradientPair V.value V.value (p+(t:ℂ)*Complex.I) + V.value (p+(t:ℂ)*Complex.I)) := by
  let T := ‖p‖/4
  let P (t : ℝ) := p+(t:ℂ)*Complex.I
  have hT : 0 < T := by dsimp [T]; positivity
  have hb' (t : ℝ) (ht : t ∈ Icc 0 T) : ‖P t‖ ≤ ‖p‖+T := by
    have H := norm_add_le p ((t:ℂ)*Complex.I)
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,Complex.norm_I,mul_one] at H
    exact H.trans (add_le_add_right ht.2 _)
  have heq : (P T).im-G (P T).re = T := by simp [P,hgraph]
  have hzero : V.value (P T) = 0 := by
    apply le_antisymm _ (V.bounds _).1
    by_contra! hpos
    have hh := hb' T ⟨hT.le,le_rfl⟩
    have H' := hfar (P T) (by dsimp [T] at hh; linarith) hpos
    rw [heq] at H'; dsimp [T] at *; linarith
  let K := 1280*‖p‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hP (t : ℝ) (ht : t ∈ Icc 0 T) : P t ∈ ball p (‖p‖/2) := by
    rw [mem_ball_iff_norm]
    have hsub : P t-p = (t:ℂ)*Complex.I := by dsimp [P]; abel
    rw [hsub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1,Complex.norm_I,mul_one]
    dsimp [T] at ht; linarith [ht.2]
  have hl := pin_local_lipschitz he.1 (by norm_num : (0:ℝ)<1/16) (by norm_num) (by linarith [he.2])
    zero_lt_one le_rfl V hb (fun z hz hρ => (H z hz hρ).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖z‖)])) hp (by linarith)
  apply physical_slice_cost (fun w => (V.bounds w).1) p hT hzero (K := ⟨K,hK⟩)
  · apply LipschitzOnWith.of_dist_le_mul
    intro t ht u hu
    have ht' := hl (P t) (hP t ht) (P u) (hP u hu)
    have hdist : dist (P t) (P u) = dist t u := by
      rw [dist_eq_norm,Real.dist_eq]
      have hpu : P t-P u = ((t-u:ℝ):ℂ)*Complex.I := by dsimp [P]; push_cast; ring
      rw [hpu,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one]
    change |V.value (P t)-V.value (P u)| ≤ K*dist t u
    rw [hdist] at ht'; simpa [K] using ht'
  · intro t ht hpos
    have H' := hb' t (Ioo_subset_Icc_self ht)
    have hm : P t ∈ pinDomain e := by
      refine ⟨?_,by dsimp [T] at H'; linarith⟩
      by_contra! hh
      have hz := V.boundary _ (fun h => hh.not_gt h.1)
      rw [capLift_inner s (by linarith [he.2])] at hz
      exact hpos.ne' hz
    exact (V.regular.differentiableOn (by decide) _ hm).differentiableAt ((pinDomain e).isOpen.mem_nhds hm)

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def reflectedEquiv (hg : Continuous g) : ℂ ≃ₜ ℂ :=
  Complex.conjLIE.toHomeomorph.trans (C.F.trans (graphReflectionHomeomorph hg))

theorem reflectedEquiv_apply (hg : Continuous g) (z : ℂ) : C.reflectedEquiv hg z = C.reflectedMap z := rfl

theorem edge_norm_le_re {L : ℝ≥0} (hg : LipschitzWith L g) :
    ∀ᵐ u : ℝ, ‖C.edgeDerivative u‖ ≤ (1+(C.slopeBound:ℝ))*(C.edgeDerivative u).re := by
  filter_upwards [C.normal_edgeDerivative hg] with u hu
  have hlim := hu.norm
  have hre := Complex.continuous_re.continuousAt.tendsto.comp hu
  apply le_of_tendsto_of_tendsto hlim (hre.const_mul (1+(C.slopeBound:ℝ))) _
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with t ht
  let z : ℂ := ⟨u,-t⟩
  have hz : z.im < 0 := neg_lt_zero.mpr ht
  have H := Complex.norm_le_abs_re_add_abs_im (deriv C.F z)
  rw [abs_of_pos (C.deriv_re _ hz)] at H
  change ‖deriv C.F z‖ ≤ (1+(C.slopeBound:ℝ))*(deriv C.F z).re
  exact H.trans (by nlinarith [C.deriv_slope z hz])

theorem scaledEdge_norm_le_re {L : ℝ≥0} (hg : LipschitzWith L g) {y : ℝ} (hy : 0 < y) :
    ∀ᵐ u : ℝ, ‖C.scaledEdge y u‖ ≤ (1+(C.slopeBound:ℝ))*(C.scaledEdge y u).re := by
  have H := (Measure.quasiMeasurePreserving_smul (volume : Measure ℝ) hy.ne').ae (C.edge_norm_le_re hg)
  filter_upwards [H] with u hu
  change ‖C.edgeDerivative (y*u)‖ ≤ (1+(C.slopeBound:ℝ))*(C.edgeDerivative (y*u)).re at hu
  simp only [scaledEdge,norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
    abs_of_pos (C.rayRadius_positive hy),Complex.div_ofReal_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rw [← mul_div_assoc,div_le_div_iff_of_pos_right (C.rayRadius_positive hy),mul_left_comm]
  exact mul_le_mul_of_nonneg_left hu hy.le

end CornerChart
end Muskat.Proof
