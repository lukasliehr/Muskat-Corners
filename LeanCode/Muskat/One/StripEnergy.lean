module

public import Muskat.Analysis.GreenCoercivity
public import Muskat.One.ExteriorPoincare

@[expose] public section

/-! # The uniform reflected energy estimate on positive-height rectangles -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff ComplexConjugate Laplacian
namespace Muskat.Proof.CornerChart
variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- The Poincaré and Young constants depend only on the common graph slope.
The term involving the fixed outer cutoff is bounded uniformly in t and e. -/
theorem fixed_strip_energy {L : ℝ≥0} (hg : LipschitzWith L g) {a β : ℝ} (ha : 0 < a) (hβ : β ∈ Ioc (0:ℝ) 1)
    (habs : 4*(4*(2+2*(L:ℝ))^2)^2*β^2 ≤ 1/4) :
    ∃ B ≥ 0, ∀ {y e s δ t : ℝ} (hy : 0 < y), e ∈ Ioo (0:ℝ) (1/64) → δ ≤ 1 → 0 < t → t ≤ 4*a →
      ∀ {b : RealField} (V : DiskObstacle e s b), (∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1) →
      (∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) →
      let D := C.scaledChart hy
      let F := D.reflectedMap
      let G := rescaleGraph g (C.F 0) (C.rayRadius y)
      let U := upperRect (4*a) t
      let q := exteriorWeight ha
      (∀ z ∈ U, ‖F z‖ < 1/64) →
      (∀ z ∈ U, β*|z.re| ≤ z.im → V.value (F z)=0) →
      (∀ z ∈ U, 0<V.value (F z) → ContDiffAt ℝ 2 G (D.F (conj z)).re ∧
        ContDiffAt ℝ 2 F z ∧ ContDiffAt ℝ 2 V.value (F z) ∧ (Δ V.value) (F z)=1) →
      IntegrableOn (greenGradient F V.value q) U → IntegrableOn (greenPotential F V.value q) U →
      IntegrableOn (greenError F V.value q) U → IntegrableOn (greenBottom F V.value q t) (Icc (-(4*a)) (4*a)) →
      IntegrableOn (fun z => traceCutoff a ha z.re ^2*V.value (F z)^2/z.re^4) U →
      IntegrableOn (fun z => q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2*gradientPair V.value V.value (F z))) U →
        (∫ z in U, q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2*(gradientPair V.value V.value (F z)+V.value (F z)))) ≤
        4*(-(∫ x in Icc (-(4*a)) (4*a), greenBottom F V.value q t x)+B*s^2) := by
  let K := 4*(2+2*(L:ℝ))^2
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨B,hB,hder⟩ := exteriorWeight_derivative_sq ha
  refine ⟨4*K*B^2*(volume.real (upperRect (4*a) 0)),by positivity,?_⟩
  intro y e s δ t hy he hδ ht htR b V hb H D F G U q hsize hcone hreg iA iP iX iY iZ iA'
  let A (z : ℂ) := q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2*gradientPair V.value V.value (F z))
  let P (z : ℂ) := q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2*V.value (F z))
  let Z (z : ℂ) := traceCutoff a ha z.re^2 * V.value (F z)^2/z.re^4
  have hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy)
  have heF : (D.F : ℂ → ℂ) = C.scaledMap y := funext (C.scaledChart_apply hy)
  have htime {z : ℂ} (hz : z ∈ U) : 0 < z.im := ht.trans_le hz.2.2.1
  have nonzero {z : ℂ} (hz : z ∈ U) (hv : 0<V.value (F z)) : z.re ≠ 0 := by
    intro he
    exact hv.ne' (hcone z hz (by rw [he,abs_zero,mul_zero]; exact (htime hz).le))
  have Dg {z : ℂ} (hz : z ∈ U) (hv : 0<V.value (F z)) :=
    (hreg z hz hv).1.differentiableAt (by decide : (2:ℕ∞ω) ≠ 0)
  have jac {z : ℂ} (hz : z ∈ U) (hv : 0<V.value (F z)) :
      chartJacobian F z = ‖deriv (C.scaledMap y) (conj z)‖^2 := by
    change chartJacobian D.reflectedMap z = _
    rw [D.reflected_jacobian (htime hz) (Dg hz hv),heF]
  have zero {z : ℂ} (hv : V.value (F z)=0) : fderiv ℝ V.value (F z) = 0 :=
    (show IsLocalMin V.value (F z) from Eventually.of_forall (fun u => hv ▸ (V.bounds u).1)).fderiv_eq_zero
  have eqA {z : ℂ} (hz : z ∈ U) : greenGradient F V.value q z = A z := by
    rcases (V.bounds (F z)).1.eq_or_lt with hv | hv
    · simp [greenGradient,A,gradientPair,spatialD,zero hv.symm]
    · simp only [greenGradient,A,jac hz hv]
  have eqP {z : ℂ} (hz : z ∈ U) : greenPotential F V.value q z = P z := by
    rcases (V.bounds (F z)).1.eq_or_lt with hv | hv
    · simp [greenPotential,P,← hv]
    · simp [greenPotential,P,jac hz hv,mul_comm]
  have hm := (upperRect_compact (4*a) t).measurableSet
  have ip : IntegrableOn P U := iP.congr_fun (fun _ hz => eqP hz) hm
  have eq : ∀ z ∈ U, q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2*(gradientPair V.value V.value (F z)+V.value (F z))) = A z+P z :=
    fun z _ => by dsimp [A,P]; ring
  rw [setIntegral_congr_fun hm eq]
  have green := unclipped_rectangle_green (R := 4*a) (t := t) (by positivity) htR
    (V.continuous.comp (D.reflectedMap_continuous hG.continuous)) (fun _ => (V.bounds _).1) (q := q)
    (fun z hz hv => ⟨(exteriorWeight_derivatives ha (nonzero hz hv)).1,(hreg z hz hv).2⟩)
    (fun x hx => by
      change traceCutoff a ha (4*a)/(4*a)=0 ∧ traceCutoff a ha (-(4*a))/(-(4*a))=0
      have hh : 3*a ≤ 4*a := by linarith
      simp only [traceCutoff_zero ha (show 3*a ≤ |4*a| from hh.trans (le_abs_self _)),
        traceCutoff_zero ha (show 3*a ≤ |-(4*a)| by rw [abs_neg]; exact hh.trans (le_abs_self _)),zero_div,and_self])
    (fun x hx => hcone ⟨x,4*a⟩ ⟨hx.1,hx.2,htR,le_rfl⟩
      ((mul_le_of_le_one_left (abs_nonneg x) hβ.2).trans (abs_le.mpr hx))) iA iP iX iY
  rw [setIntegral_congr_fun hm (fun z hz => eqA hz),setIntegral_congr_fun hm (fun z hz => eqP hz)] at green
  have poincare := C.exterior_vertical_poincare hy ha ⟨ht,htR⟩ he hδ ⟨hβ.1.le,hβ.2⟩ hg V hb H hsize hcone
    (fun _ hz hp => Dg hz hp) iZ iA'
  apply absorb_strip_energy ha ht.le hK habs iA' ip iX iZ (fun z _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (gradientPair_nonneg V.value (F z))))
    (fun z _ => mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (V.bounds _).1)) _ green poincare
  intro z hz
  let d := ‖deriv (C.scaledMap y) (conj z)‖
  let v := V.value (F z)
  let W := gradientPair V.value V.value (F z)
  by_cases hv : 0 < v
  · have hh := D.fluxX_reflected_bound hG (htime hz) (Dg hz hv) V.value
    rw [heF] at hh
    have H' := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hh
    have hf' : fluxX F V.value z^2 ≤ K*(d^2*W) := by
      have hgrad := opNorm_sq_le_gradientPair V.value (F z)
      rw [Real.norm_eq_abs,sq_abs] at H'
      change fluxX F V.value z^2 ≤ (‖fderiv ℝ V.value (F z)‖*((2+2*(L:ℝ))*d))^2 at H'
      dsimp [K]
      nlinarith only [H',mul_le_mul_of_nonneg_right hgrad (sq_nonneg ((2+2*(L:ℝ))*d)),
        mul_nonneg (mul_nonneg (sq_nonneg (2+2*(L:ℝ))) (sq_nonneg d)) (gradientPair_nonneg V.value (F z))]
    have hZ : (q z/z.re)^2*v^2 = Z z := by dsimp [q,exteriorWeight,Z,v]; ring
    have h := exterior_cross_inequality (q := q z) (v := v) (P := d^2*v) hK
      (mul_nonneg (sq_nonneg d) (V.bounds _).1) hf' (hder z (nonzero hz hv))
    rw [hZ] at h
    change (A z + P z)/2 ≤ A z+P z+greenError F V.value q z+4*K*(B^2*s^2+Z z)
    have hE : greenError F V.value q z = 2*q z*v*fderiv ℝ q z 1*fluxX F V.value z := by
      unfold greenError; rw [(exteriorWeight_derivatives ha (nonzero hz hv)).2.2]; dsimp [v]; ring
    rw [hE]
    change (q z^2*(d^2*W)+q z^2*(d^2*v))/2 ≤ q z^2*(d^2*W)+q z^2*(d^2*v)+_+_
    nlinarith only [h, mul_le_mul_of_nonneg_left ((sq_le_sq₀ (V.bounds (F z)).1 ((V.bounds (F z)).1.trans (V.bounds (F z)).2)).mpr (V.bounds (F z)).2)
      (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ)≤4) hK.le) (sq_nonneg B))]
  · have heq : V.value (F z)=0 := le_antisymm (le_of_not_gt hv) (V.bounds _).1
    simp [P,greenError,gradientPair,spatialD,zero heq,heq]
    positivity

end Muskat.Proof.CornerChart
