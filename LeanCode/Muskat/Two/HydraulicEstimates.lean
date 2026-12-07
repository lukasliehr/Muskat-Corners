module

public import Muskat.Two.WeightedLimit
public import Muskat.Two.HydraulicState

@[expose] public section

/-! Dissipation bounds yield spatially local estimates, uniform in time,
for both components of the origin-normalized hydraulic coordinate. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem weightedEnergy_physical {I : Set ℝ} (S : TwoFluid I) (t R : ℝ) :
    weightedEnergy (viscosityAt S t) (hydraulicGradient S t-horizontalField (hydraulicSlope S)) 0 R = sliceDissipation S t R := by
  simp only [weightedEnergy,sliceDissipation,physicalGradient_formula,norm_mul,norm_neg,Complex.norm_I,one_mul]

theorem diskEnergy_physical {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (ht : t ∈ I) (H : HydraulicState S t)
    {a M : ℝ} (hb : DissipationBound S a M t) {R : ℝ} (hR : 1 ≤ R) :
    diskEnergy (hydraulicGradient S t-horizontalField (hydraulicSlope S)) 0 R ≤
      (M/min S.μLower S.μUpper)*R^(2*a) := by
  have K := isCompact_closedBall (0:ℂ) R
  have hh := weightedEnergy_lower (viscosityAt_measurable S ht) (lt_min S.viscosities.1 S.viscosities.2)
    (phase_range (S.f t) S.μLower S.μUpper) (((H.stream_gradient.1 _ K).2).sub (horizontalField_memLp (hydraulicSlope S) K))
  rw [weightedEnergy_physical] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ (lt_min S.viscosities.1 S.viscosities.2),mul_comm]
  exact hh.trans (hb R hR)

theorem diskEnergy_add_affine {G : ℂ → ℂ} (b : ℝ) {x : ℂ} {R : ℝ} (hG : MemLp G 2 (volume.restrict (closedBall x R))) :
    diskEnergy G x R ≤ 2*diskEnergy (G-horizontalField b) x R+2*volume.real (closedBall x R)*b^2 := by
  have hc := horizontalField_memLp b (isCompact_closedBall x R)
  have hh := diskEnergy_sub_le x R (hG.sub hc) hc.neg
  have he : G-horizontalField b - -horizontalField b = G := by abel
  rw [he] at hh
  have hC : diskEnergy (-horizontalField b) x R = volume.real (closedBall x R)*b^2 := by
    simp [diskEnergy,energyDensity,horizontalField]
  rw [hC] at hh; linarith

theorem normalized_value_bound {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ B > 0, ∀ {w : ℂ → ℝ} {D : ℂ → ℂ} {m : ℂ → ℝ}, Continuous w → w 0 = 0 →
      WeakSpatialGradient w D → ConductiveGradient m D → Measurable m → (∀ z, l ≤ m z ∧ m z ≤ M) →
      ∀ R > 0, ∀ z ∈ closedBall (0:ℂ) R, |w z| ≤ B*Real.sqrt (diskEnergy D 0 (5*R)) := by
  obtain ⟨B,hB,α,hα,hrep⟩ := streamHolder hl hM
  refine ⟨B,hB,?_⟩
  intro w D m cw h0 hD hC hm he R hR z hz
  have hh := hrep hD hC hm he
  have eqw := Measure.eq_of_ae_eq hh.2.1 hh.1 cw
  have h := hh.2.2.2 0 R hR z hz 0 (mem_closedBall_self hR.le)
  rw [eqw,h0,sub_zero] at h
  have hr : (dist z 0/R)^α ≤ 1 := Real.rpow_le_one (by positivity) ((div_le_one hR).mpr (mem_closedBall.mp hz)) hα.le
  exact h.trans (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hr hB.le).trans_eq (mul_one B)) (Real.sqrt_nonneg _))

/-- Every energy sublevel gives a common local supremum bound on the pair. -/
theorem hydraulic_locally_bounded {I : Set ℝ} (S : TwoFluid I) {a P : ℝ} (t : ℕ → I)
    (H : ∀ n, HydraulicState S (t n)) (ht : ∀ n, DissipationBound S a P (t n)) :
    ∀ K : Set ℂ, IsCompact K → ∃ A : ℝ, ∀ n z, z ∈ K → |(H n).stream z|+|(H n).conjugate z| ≤ A := by
  let l := min S.μLower S.μUpper
  let M := max S.μLower S.μUpper
  let b := hydraulicSlope S
  have hl : 0 < l := lt_min S.viscosities.1 S.viscosities.2
  have hM : 0 < M := S.viscosities.1.trans_le (le_max_left ..)
  obtain ⟨B,hB,hvalue⟩ := normalized_value_bound hl hM
  obtain ⟨F,hF,hconj⟩ := normalized_value_bound (inv_pos.mpr hM) (inv_pos.mpr hl)
  intro K hK
  obtain ⟨R₀,hR₀,hsub⟩ := hK.isBounded.exists_pos_norm_lt
  let R := R₀+1
  have hR : 0 < R := by dsimp only [R]; positivity
  have hR' : 1 ≤ 5*R := by dsimp only [R]; linarith
  let Y := closedBall (0:ℂ) (5*R)
  let A := 2*((P/l)*(5*R)^(2*a))+2*volume.real Y*b^2
  have hA (n) : diskEnergy (hydraulicGradient S (t n)) 0 (5*R) ≤ A := by
    have hh := diskEnergy_add_affine b (((H n).stream_gradient.1 Y (isCompact_closedBall ..)).2)
    exact hh.trans (add_le_add_left (mul_le_mul_of_nonneg_left (diskEnergy_physical (t n).property (H n) (ht n) hR')
      (by norm_num : (0:ℝ) ≤ 2)) _)
  refine ⟨B*Real.sqrt A+F*Real.sqrt (M^2*A),?_⟩
  intro n z hz
  have he := phase_range (S.f (t n)) S.μLower S.μUpper
  have hpos (z) := hl.trans_le (he z).1
  have hz' : z ∈ closedBall (0:ℂ) R := mem_closedBall_zero_iff.mpr (by dsimp only [R]; linarith [hsub z hz])
  have hm := viscosityAt_measurable S (t n).property
  have h₁ := hvalue (H n).stream_cont (H n).stream_zero (H n).stream_gradient (H n).stream_equation hm he R hR z hz'
  have h₂ := hconj (H n).conjugate_cont (H n).conjugate_zero (H n).conjugate_gradient (H n).conjugate_equation hm.inv
    (fun z => ⟨inv_anti₀ (hpos z) (he z).2,inv_anti₀ hl (he z).1⟩) R hR z hz'
  have hg := diskEnergy_conjugate (H n).conjugate_gradient (fun K hK => ((H n).stream_gradient.1 K hK).2)
    (M := M) (fun z => by rw [viscosityAt,abs_of_pos (hpos z)]; exact (he z).2) 0 (5*R)
  exact add_le_add (h₁.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hA n)) hB.le))
    (h₂.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hg.trans (mul_le_mul_of_nonneg_left (hA n) (sq_nonneg _)))) hF.le))

end Muskat.Two
