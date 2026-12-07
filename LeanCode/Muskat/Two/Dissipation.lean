module

public import Muskat.Two.Darcy

@[expose] public section

/-! Dissipation gives subquadratic growth of the spatial L¹ mass. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace Muskat.Two

/-- On equal-viscosity slices the disk L¹ mass of the velocity is at most
C R^(1+a), with the same exponent a<1 as in the supplied dissipation. -/
theorem velocity_l1_growth {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower = S.μUpper) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧ ∀ t ∈ I, ∃ C : ℝ, 0 ≤ C ∧ ∀ R ≥ 1,
      (∫ z in Metric.ball 0 R, ‖S.u t z‖) ≤ C * R^(1+a) := by
  obtain ⟨a,ha,ha',h⟩ := S.dissipation
  refine ⟨a,ha,ha',?_⟩
  intro t ht
  obtain ⟨M,hM⟩ := h t ht
  obtain ⟨_,hK,_⟩ := darcyComponents S ht
  let μ := S.μLower
  have hp : 0 < μ := S.viscosities.1
  let C := Real.pi+(|M|/μ)
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  intro R hR
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let B := Metric.ball (0 : ℂ) R
  letI : IsFiniteMeasure (volume.restrict B) := isFiniteMeasure_restrict.mpr (measure_ne_top_of_subset Metric.ball_subset_closedBall (isCompact_closedBall (0:ℂ) R).measure_lt_top.ne)
  have hu : MemLp (S.u t) 2 (volume.restrict B) :=
    ((hK (Metric.closedBall 0 R) (isCompact_closedBall _ _)).2.1).mono_measure
      (Measure.restrict_mono Metric.ball_subset_closedBall le_rfl)
  have he : (∫ z in B, ‖S.u t z‖^2) ≤ (|M|/μ)*R^(2*a) := by
    have hm := hM R hR
    simp only [← hμ,phaseValue,ite_self,integral_const_mul] at hm
    calc
      _ ≤ M*R^(2*a)/μ := (le_div_iff₀ hp).mpr (by simpa only [mul_comm _ μ] using hm)
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        gcongr; exact le_abs_self _
  let s := R^(a-1)
  have hs : 0 < s := Real.rpow_pos_of_pos hRp _
  have hE : IntegrableOn (fun z => ‖S.u t z‖^2) B := hu.integrable_norm_pow (by norm_num)
  have hm : volume.real B = R^2*Real.pi := by
    simp [B,measureReal_def,Complex.volume_ball,ENNReal.toReal_ofReal hRp.le]
  have hmass := integral_mono ((hu.integrable (by norm_num)).norm)
    ((integrable_const s).add (hE.div_const s))
    (fun z => show ‖S.u t z‖ ≤ s+‖S.u t z‖^2/s by
      rw [← sub_le_iff_le_add',le_div_iff₀ hs]
      nlinarith [sq_nonneg (‖S.u t z‖-s),mul_nonneg (norm_nonneg (S.u t z)) hs.le])
  dsimp only [Pi.add_apply] at hmass
  simp only [integral_add (integrable_const s) (hE.div_const _),integral_const,
    measureReal_restrict_apply_univ,smul_eq_mul,integral_div] at hmass
  apply hmass.trans
  rw [hm]
  calc
    _ ≤ R^2*Real.pi*s + ((|M|/μ)*R^(2*a))/s := by gcongr
    _ = _ := by
      have h₁ : R^2*s = R^(1+a) := by
        dsimp only [s]; rw [← Real.rpow_two,← Real.rpow_add hRp]; congr 1; ring
      have h₂ : R^(2*a)/s = R^(1+a) := by
        dsimp only [s]; rw [← Real.rpow_sub hRp]; congr 1; ring
      dsimp only [C]
      rw [add_mul,← h₁]
      rw [← h₁] at h₂
      linear_combination (|M|/μ)*h₂

end Muskat.Two
