module

public import Muskat.One.Reciprocal
public import Muskat.One.ReleasedAnalytic

@[expose] public section

/-! Positive-time contact forces the initial pressure accumulation to be finite. -/

noncomputable section

open Set Filter MeasureTheory Function Real Metric InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof

namespace CornerChart

variable {S : OneFluid} {x₀ : ℝ} (C : CornerChart (S.f 0) x₀)

/-- Integrating the shell derivative only up to the observation scale retains
the reciprocal of the actual ray load at that scale. -/
theorem contact_integral_ray_bound {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    (hF : IsPressureCoordinate S x₀ C.F) :
    ∃ c > 0, ∃ r > 0, ∀ t > 0, witness S t (apex (S.f 0) x₀) = 0 →
      ∀ b > 0, b ≤ r → ENNReal.ofReal c * scaleIntegral C.F (apex (S.f 0) x₀) b ≤
        ENNReal.ofReal (potential S.p t (pressureRay C.F b) / b)⁻¹ := by
  obtain ⟨c,hc,r,hr,hflux⟩ := C.shellReciprocal hs hF
  refine ⟨c,hc,r,hr,?_⟩
  intro t ht hzero b hbp hbr
  let h := rayTrace S C.F t
  let R (y : ℝ) := t + poissonRatio h y
  let G (y : ℝ) := (R y)⁻¹
  let d (y : ℝ) := fluxVariation h y/(y*(R y)^2)
  have ch : Continuous h := (witness_continuous S _).comp (C.F.continuous.comp Complex.continuous_ofReal)
  have hn (u : ℝ) : 0 ≤ h u := witness_nonneg S t _
  obtain ⟨M,hM⟩ := C.rayTrace_bound (S := S) ht
  have H (y : ℝ) : t ≤ R y := le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr pi_pos.le)
    (integral_nonneg (fun x => div_nonneg (hn _) (by positivity))))
  have hD (y : ℝ) (hy : 0 < y) : HasDerivAt G (d y) y := by
    have HD := ((hasDerivAt_poissonRatio ch.measurable hM hy).const_add t).inv (ht.trans_le (H y)).ne'
    apply HD.congr_deriv
    dsimp [d,R,fluxVariation]
    field_simp
  have hmono : MonotoneOn G (Ioo 0 b) := by
    intro x hx y hy hxy
    exact inv_anti₀ (ht.trans_le (H y)) (add_le_add_right
      (poissonRatio_antitone ch.measurable hn hM hx.1 hy.1 hxy) t)
  have hi := lintegral_deriv_eq_volume_image_of_monotoneOn measurableSet_Ioo
    (fun y (hy : y ∈ Ioo 0 b) => (hD y hy.1).hasDerivWithinAt) hmono
  have hsub : G '' Ioo 0 b ⊆ Icc 0 (R b)⁻¹ := by
    rintro _ ⟨y,hy,rfl⟩
    exact ⟨inv_nonneg.mpr (ht.trans_le (H y)).le,inv_anti₀ (ht.trans_le (H b)) (add_le_add_right
      (poissonRatio_antitone ch.measurable hn hM hy.1 hbp hy.2.le) t)⟩
  rw [pressure_ray_formula S ht C.F hF C.real_boundary hbp]
  change _ ≤ ENNReal.ofReal (R b)⁻¹
  apply le_trans _ (hi.le.trans ((measure_mono hsub).trans_eq (by rw [Real.volume_Icc,sub_zero])))
  unfold scaleIntegral
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_mono' measurableSet_Ioo
  intro y hy
  rw [← ENNReal.ofReal_mul hc.le]
  apply ENNReal.ofReal_le_ofReal
  have Hf := hflux t ht y hy.1 (hy.2.le.trans hbr) (by rw [hzero]; exact sq_nonneg _)
  have hr' : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.1.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  change c * (y/C.rayRadius y^2) * R y^2 ≤ fluxVariation h y at Hf
  change c * (‖pressureRay C.F y-apex (S.f 0) x₀‖^2)⁻¹ ≤ fluxVariation h y/(y*R y^2)
  rw [← C.tip]
  change c*(C.rayRadius y^2)⁻¹ ≤ _
  rw [le_div_iff₀ (mul_pos hy.1 (sq_pos_of_pos (ht.trans_le (H y))))]
  linarith [show c*(C.rayRadius y^2)⁻¹*(y*R y^2) = c*(y/C.rayRadius y^2)*R y^2 by ring]

/-- Uniform integral upper bound under contact at time t. -/
theorem contact_scale_integral {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    (hF : IsPressureCoordinate S x₀ C.F) :
    ∃ c > 0, ∃ r > 0, ∀ t > 0, witness S t (apex (S.f 0) x₀) = 0 →
      ENNReal.ofReal c * scaleIntegral C.F (apex (S.f 0) x₀) r ≤ ENNReal.ofReal t⁻¹ := by
  obtain ⟨c,hc,r,hr,H⟩ := C.contact_integral_ray_bound hs hF
  exact ⟨c,hc,r,hr,fun t ht hz => (H t ht hz r hr le_rfl).trans (ENNReal.ofReal_le_ofReal
    (inv_anti₀ ht (time_le_rayRatio S ht.le hF hr)))⟩

end CornerChart

theorem exists_normalized_cornerChart (S : OneFluid) (x₀ : ℝ) :
    ∃ C : CornerChart (S.f 0) x₀, IsPressureCoordinate S x₀ C.F := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨F,h₀,hb,hd,_,hP,hB,hr⟩ := exists_normalized_pressure_chart hL hH (S.pressure 0 le_rfl) x₀
  let C : CornerChart (S.f 0) x₀ := ⟨F,h₀,hd,hB,fun z hz => (hr z hz).1,L,fun z hz => (hr z hz).2⟩
  exact ⟨C,hd.differentiableOn,hb,h₀,F.continuous.continuousWithinAt,fun z hz => hP z hz⟩

/-- At every strictly positive contact time the complete physical vertical integral is finite. -/
theorem contactNecessary (S : OneFluid) {x₀ mL mR t R : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    (ht : 0 < t) (hR : 0 < R) (hcontact : witness S t (apex (S.f 0) x₀) = 0) :
    accumulation (S.p 0) (apex (S.f 0) x₀) R < ⊤ := by
  obtain ⟨C,hF⟩ := exists_normalized_cornerChart S x₀
  obtain ⟨c,hc,r,hr,hI⟩ := C.contact_scale_integral hs hF
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  apply (C.accumulation_iff_scaleIntegral (S.pressure 0 le_rfl)
    (fun w hw => hF.2.2.2.2 w hw) hL hH hs hR hr).mpr
  exact ENNReal.lt_top_of_mul_ne_top_right ((hI t ht hcontact).trans_lt ENNReal.ofReal_lt_top).ne
    (ENNReal.ofReal_pos.mpr hc).ne'

/-- The divergent-accumulation alternative of Theorem 2.1, including its
single interval of analyticity for every positive time. -/
theorem pressure_criterion_divergent (S : OneFluid) {x₀ mL mR R : ℝ}
    (hs : InitialSides (S.f 0) x₀ mL mR) (hR : 0 < R)
    (hinf : accumulation (S.p 0) (apex (S.f 0) x₀) R = ⊤) :
    S.releaseTime x₀ = 0 ∧ ∃ a b : ℝ, x₀ ∈ Ioo a b ∧
      ∀ t > 0, AnalyticOnNhd ℝ (S.f t) (Ioo a b) := by
  have hT : S.releaseTime x₀ = 0 := by
    apply Eq.symm
    apply (releaseTime_nonneg S x₀).eq_of_not_lt
    intro ht
    have hf := contactNecessary S hs (half_pos ht) hR (witness_zero_before_release S (half_lt_self ht))
    exact hf.ne hinf
  exact ⟨hT,fixed_analytic_interval S hs hT⟩

end Muskat.Proof
