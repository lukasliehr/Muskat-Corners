module

public import Muskat.One.Necessity
public import Muskat.One.LoadLimits

@[expose] public section

/-! # The uniform pressure and potential bounds at vertical samples -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem CornerChart.rayDepth_strictMono {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) :
    StrictMonoOn C.rayDepth (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) C.rayDepth_continuous.continuousOn
  intro y hy
  rw [interior_Ici] at hy
  exact (C.rayDepth_deriv hy).deriv ▸ C.deriv_re _ (by simpa)

theorem CornerChart.rayDepth_covers {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) {y₀ : ℝ} (hy : 0 < y₀) :
    0 < C.rayDepth y₀ ∧ ∀ r ∈ Ioc 0 (C.rayDepth y₀), ∃ y ∈ Ioc 0 y₀, C.rayDepth y = r := by
  have H : C.rayDepth 0 = 0 := by simp [CornerChart.rayDepth]
  refine ⟨H ▸ C.rayDepth_strictMono (show (0:ℝ) ∈ Ici (0:ℝ) by simp) hy.le hy,?_⟩
  intro r hr
  obtain ⟨y,hy',he⟩ := intermediate_value_Icc hy.le C.rayDepth_continuous.continuousOn
    (show r ∈ Icc (C.rayDepth 0) (C.rayDepth y₀) from ⟨by rw [H]; exact hr.1.le,hr.2⟩)
  refine ⟨y,⟨lt_of_le_of_ne hy'.1 ?_,hy'.2⟩,he⟩
  rintro rfl
  exact hr.1.ne (H.symm.trans he)

/-- Both sample estimates in Theorem 3.3, whenever the later load is finite.
The sampling radius and constants are chosen once for all times. -/
theorem sample_amplification (S : OneFluid) {x₀ mL mR : ℝ}
    (hs : InitialSides (S.f 0) x₀ mL mR) {F : ℂ → ℂ} (hF : IsPressureCoordinate S x₀ F) :
    let A := sample (apex (S.f 0) x₀)
    ∃ B > 0, ∃ r₁ > 0, ∀ {t : ℝ}, 0 < t → loadFactor S F t ≠ ⊤ → ∀ r ∈ Ioc 0 r₁,
      (t*S.p 0 (A r) ≤ potential S.p t (A r) ∧ potential S.p t (A r) ≤ B*(loadFactor S F t).toReal*S.p 0 (A r)) ∧
      ∀ s ∈ Ico 0 t, S.p 0 (A r) ≤ S.p s (A r) ∧ S.p s (A r) ≤ B*(loadFactor S F t).toReal/(t-s)*S.p 0 (A r) := by
  intro A
  obtain ⟨C,hC⟩ := exists_normalized_cornerChart S x₀
  have he := pressureCoordinate_unique hF hC
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨K,hK,B,hB,Y,hY,H⟩ := C.vertical_ray_comparison hL hs
  obtain ⟨hr,cover⟩ := C.rayDepth_covers hY
  obtain ⟨M,hM⟩ := S.bounded
  have hP := H (S.p 0) (S.pressure 0 le_rfl).1 (pressure_nonneg (S.pressure 0 le_rfl))
    (S.pressure 0 le_rfl).2.1 (pressure_cone_antitone hL (fun x => (abs_le.mp (hM x)).2) (S.pressure 0 le_rfl))
  refine ⟨B/K,div_pos hB hK,C.rayDepth Y,hr,?_⟩
  intro t ht hfin r hrr
  obtain ⟨y,⟨hy,hy'⟩,heq⟩ := cover r hrr
  have hp := (hP y hy hy').1
  have hz : (-(y:ℂ)*Complex.I).im < 0 := by simpa
  have he' : pressureRay F y = pressureRay C.F y := he hz
  have hpy : S.p 0 (pressureRay C.F y) = y := by simpa [pressureRay] using hC.2.2.2.2 _ hz
  rw [hpy,heq] at hp
  have hW := (H (witness S t) (witness_continuous S _) (witness_nonneg S t)
    (witness_harmonic_initial S ht.le) (witness_cone_mono S hL ht.le) y hy hy').2
  rw [heq,← he'] at hW
  have hl := (ENNReal.ofReal_le_iff_le_toReal hfin).mp (ray_load_le S F t hy)
  rw [← witness_eq_potential S ht.le] at hl
  have hupper : witness S t (A r) ≤ B/K*(loadFactor S F t).toReal*S.p 0 (A r) := by
    have H₁ := mul_le_mul_of_nonneg_left ((div_le_iff₀ hy).mp hl) hB.le
    have H₂ := mul_le_mul_of_nonneg_left hp (mul_nonneg hB.le (ENNReal.toReal_nonneg (a := loadFactor S F t)))
    change K*y ≤ S.p 0 (A r) at hp
    change witness S t (A r) ≤ _ at hW
    have hm : B*(loadFactor S F t).toReal*y ≤ (B/K)*(loadFactor S F t).toReal*S.p 0 (A r) := by
      rw [show B/K*(loadFactor S F t).toReal*S.p 0 (A r) =
        (B*(loadFactor S F t).toReal*S.p 0 (A r))/K by ring,le_div_iff₀ hK]
      change B*(loadFactor S F t).toReal*(K*y) ≤ B*(loadFactor S F t).toReal*S.p 0 (A r) at H₂
      linarith only [H₂]
    exact hW.trans (H₁.trans (by linarith only [hm]))
  refine ⟨⟨?_,?_⟩,?_⟩
  · have H' := (pressure_increment_bounds S (s := 0) le_rfl ht (A r)).1
    simpa [← witness_eq_potential S ht.le] using H'
  · rwa [← witness_eq_potential S ht.le]
  · intro s hst
    refine ⟨pressure_mono S le_rfl hst.1 _,?_⟩
    have H' := (pressure_increment_bounds S hst.1 hst.2 (A r)).1
    have hh := witness_nonneg S s (A r)
    rw [show B/K*(loadFactor S F t).toReal/(t-s)*S.p 0 (A r) =
      (B/K*(loadFactor S F t).toReal*S.p 0 (A r))/(t-s) by ring,le_div_iff₀ (sub_pos.mpr hst.2)]
    linarith only [H',hh,hupper]

end Muskat.Proof
