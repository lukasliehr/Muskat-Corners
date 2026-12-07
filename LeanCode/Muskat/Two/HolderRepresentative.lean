module

public import Muskat.Two.MeanControl

@[expose] public section

/-! The continuous representative selected by limits of disk means. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

def meanLimit (w : ℂ → ℝ) (x : ℂ) (R : ℝ) :=
  limUnder atTop (fun n : ℕ => diskMean w x (dyadicRadius R n))

def continuousRepresentative (w : ℂ → ℝ) := fun x => meanLimit w x 1

theorem sqrt_lt_one_of_mem {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) : Real.sqrt θ < 1 := by
  nlinarith [Real.sq_sqrt hθ.1.le,hθ.2,sq_nonneg (Real.sqrt θ-1)]

def meanConstant := Real.sqrt (32/Real.pi)*2

theorem dyadicRadius_positive {R : ℝ} (hR : 0 < R) (n : ℕ) : 0 < dyadicRadius R n := by
  dsimp [dyadicRadius]; positivity

theorem energy_sqrt_dyadic {D : ℂ → ℂ} {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : EnergyContracts D θ)
    (x : ℂ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    Real.sqrt (diskEnergy D x (dyadicRadius R n)) ≤ (Real.sqrt θ)^n*Real.sqrt (diskEnergy D x R) := by
  have hh := Real.sqrt_le_sqrt (hd.dyadic hθ.1 x hR n)
  have he (n : ℕ) : Real.sqrt (θ^n) = (Real.sqrt θ)^n := by
    induction n with
    | zero => simp
    | succ n ih => simp only [pow_succ,Real.sqrt_mul (pow_nonneg hθ.1.le _),ih]
  simpa only [Real.sqrt_mul (pow_nonneg hθ.1.le _),he] using hh

theorem dyadicMean_limit {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : EnergyContracts D θ) (x : ℂ) {R : ℝ} (hR : 0 < R) :
    Tendsto (fun n => diskMean w x (dyadicRadius R n)) atTop (𝓝 (meanLimit w x R)) ∧
    |diskMean w x R - meanLimit w x R| ≤ meanConstant*Real.sqrt (diskEnergy D x R)/(1-Real.sqrt θ) := by
  let f (n : ℕ) := diskMean w x (dyadicRadius R n)
  let A := meanConstant*Real.sqrt (diskEnergy D x R)
  have hK : 0 ≤ meanConstant := by dsimp [meanConstant]; positivity
  have hdif (n) : dist (f n) (f (n+1)) ≤ A*(Real.sqrt θ)^n := by
    have hh := dyadicRadius_positive hR n
    have hnext := dyadicRadius_positive hR (n+1)
    have hscale : dyadicRadius R n = 2*dyadicRadius R (n+1) := by rw [dyadicRadius_succ]; ring
    have hle : dyadicRadius R (n+1) ≤ dyadicRadius R n := by rw [dyadicRadius_succ]; linarith
    have hv := diskMean_compare (x := x) (y := x) hw hnext hh (closedBall_subset_closedBall hle) hscale.le
    rw [Real.dist_eq,abs_sub_comm]
    exact hv.trans ((mul_le_mul_of_nonneg_left (energy_sqrt_dyadic hθ hd x hR n) hK).trans_eq (by dsimp [A]; ring))
  have hs : Real.sqrt θ < 1 := sqrt_lt_one_of_mem hθ
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric (Real.sqrt θ) A hs hdif)
  have hy' : meanLimit w x R = y := hy.limUnder_eq
  rw [hy']
  refine ⟨hy,?_⟩
  have hh := dist_le_of_le_geometric_of_tendsto₀ (Real.sqrt θ) A hs hdif hy
  simpa only [f,Real.dist_eq,dyadicRadius,pow_zero,mul_one,A] using hh

theorem meanLimit_scale_eq {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : EnergyContracts D θ) (x : ℂ) {r R : ℝ} (hr : 0 < r)
    (hR : r ≤ R) : meanLimit w x r = meanLimit w x R := by
  have hRp := hr.trans_le hR
  have h₁ := (dyadicMean_limit hw hθ hd x hr).1
  have h₂ := (dyadicMean_limit hw hθ hd x hRp).1
  let B := Real.sqrt (32/Real.pi)*(R/r)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hin (n : ℕ) :
      |diskMean w x (dyadicRadius r n)-diskMean w x (dyadicRadius R n)| ≤
        (B*Real.sqrt (diskEnergy D x R))*(Real.sqrt θ)^n := by
    have hsub : dyadicRadius r n ≤ dyadicRadius R n := by dsimp [dyadicRadius]; gcongr
    have hh := diskMean_compare_ratio (x := x) (y := x) hw (dyadicRadius_positive hr n) (dyadicRadius_positive hRp n)
      (closedBall_subset_closedBall hsub)
    have he : dyadicRadius R n/dyadicRadius r n = R/r := by
      exact mul_div_mul_right _ _ (pow_ne_zero _ (by norm_num : (1/2:ℝ) ≠ 0))
    rw [he] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left (energy_sqrt_dyadic hθ hd x hRp n) hB).trans_eq (by ring))
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.sqrt_nonneg θ) (sqrt_lt_one_of_mem hθ)).const_mul
    (B*Real.sqrt (diskEnergy D x R))
  have h := squeeze_zero' (.of_forall fun _ => abs_nonneg _) (.of_forall hin) (by simpa only [mul_zero] using hlim)
  have he := tendsto_nhds_unique (h₁.sub h₂).abs h
  exact sub_eq_zero.mp (abs_eq_zero.mp he)

theorem diskMean_close_to_representative {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : EnergyContracts D θ) (x : ℂ) {R : ℝ} (hR : 0 < R) :
    |diskMean w x R-continuousRepresentative w x| ≤
      meanConstant*Real.sqrt (diskEnergy D x R)/(1-Real.sqrt θ) := by
  have hh : meanLimit w x R = meanLimit w x 1 := by
    rcases le_total R 1 with h | h
    · exact meanLimit_scale_eq hw hθ hd x hR h
    · exact (meanLimit_scale_eq hw hθ hd x zero_lt_one h).symm
  simpa only [hh,continuousRepresentative] using (dyadicMean_limit hw hθ hd x hR).2

theorem representative_ae {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : EnergyContracts D θ) :
    continuousRepresentative w =ᵐ[volume] w := by
  have hl := locallyIntegrable_of_compact_memLp (fun K hK => (hw.1 K hK).1)
  have hh := IsUnifLocDoublingMeasure.ae_tendsto_average (μ := (volume : Measure ℂ)) hl 1
  filter_upwards [hh] with x hx
  have hr : Tendsto (dyadicRadius 1) atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · change Tendsto (fun n : ℕ => 1*(1/2:ℝ)^n) atTop (𝓝 0)
      simpa only [one_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1/2:ℝ) < 1))
    · exact .of_forall fun n => dyadicRadius_positive zero_lt_one n
  have h := hx (fun _ : ℕ => x) (dyadicRadius 1) hr (.of_forall fun n => by
    rw [one_mul]; exact mem_closedBall_self (dyadicRadius_positive zero_lt_one n).le)
  apply tendsto_nhds_unique (dyadicMean_limit hw hθ hd x zero_lt_one).1
  simpa only [average_eq,measureReal_restrict_apply_univ,smul_eq_mul,inv_mul_eq_div,diskMean] using h

/-- Two point oscillation in terms of energy on the disk of twice their
separation. The constant diverges only at the limiting contraction θ=1. -/
theorem representative_oscillation {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {θ : ℝ} (hθ : θ ∈ Ioo (0:ℝ) 1) (hd : EnergyContracts D θ) (x y : ℂ) :
    |continuousRepresentative w x-continuousRepresentative w y| ≤
      (2*meanConstant/(1-Real.sqrt θ)+2*meanConstant) *Real.sqrt (diskEnergy D x (2*dist x y)) := by
  let d := dist x y
  have hs := sqrt_lt_one_of_mem hθ
  have hp : 0 ≤ meanConstant := by dsimp [meanConstant]; positivity
  by_cases h : x = y
  · subst y; simp only [sub_self,abs_zero]; positivity
  have hpos : 0 < d := dist_pos.mpr h
  have hdouble : 0 < 2*d := by positivity
  have hB₁ : closedBall x d ⊆ closedBall x (2*d) := closedBall_subset_closedBall (by linarith)
  have hB₂ : closedBall y d ⊆ closedBall x (2*d) := by
    intro z hz
    change dist z x ≤ _
    have ht := dist_triangle z y x
    rw [dist_comm y x] at ht
    change dist z y ≤ d at hz
    change dist z x ≤ 2*dist x y
    dsimp [d] at hz
    linarith
  have h₁ := diskMean_close_to_representative hw hθ hd x hpos
  have h₂ := diskMean_close_to_representative hw hθ hd y hpos
  have h₃ := diskMean_compare hw hpos hdouble hB₁ le_rfl
  have h₄ := diskMean_compare hw hpos hdouble hB₂ le_rfl
  let E := Real.sqrt (diskEnergy D x (2*d))
  have hbound {z : ℂ} (h : closedBall z d ⊆ closedBall x (2*d)) :
      meanConstant*Real.sqrt (diskEnergy D z d)/(1-Real.sqrt θ) ≤ meanConstant*E/(1-Real.sqrt θ) := by
    apply div_le_div_of_nonneg_right _ (sub_nonneg.mpr hs.le)
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (diskEnergy_subset hw h)) hp
  have h₁' := h₁.trans (hbound hB₁)
  have h₂' := h₂.trans (hbound hB₂)
  change |diskMean w x d-diskMean w x (2*d)| ≤ meanConstant*E at h₃
  change |diskMean w y d-diskMean w x (2*d)| ≤ meanConstant*E at h₄
  change _ ≤ (2*meanConstant/(1-Real.sqrt θ)+2*meanConstant)*E
  rw [add_mul,div_mul_eq_mul_div,show 2*meanConstant*E/(1-Real.sqrt θ) = 2*(meanConstant*E/(1-Real.sqrt θ)) by ring]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h₁').1,(abs_le.mp h₁').2,(abs_le.mp h₂').1,(abs_le.mp h₂').2,
    (abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,(abs_le.mp h₄).2],by
    linarith [(abs_le.mp h₁').1,(abs_le.mp h₁').2,(abs_le.mp h₂').1,(abs_le.mp h₂').2,
      (abs_le.mp h₃).1,(abs_le.mp h₃).2,(abs_le.mp h₄).1,(abs_le.mp h₄).2]⟩

/-- Planar Hölder regularity with quantitative interior control for fully
weak transmission solutions. A disk of radius 5R controls every pair in the
disk of radius R. All constants are uniform in the measurable conductivity. -/
theorem streamHolder {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ C > 0, ∃ α : ℝ, 0 < α ∧ ∀ {w : ℂ → ℝ} {D : ℂ → ℂ} {c : ℂ → ℝ},
      WeakSpatialGradient w D → ConductiveGradient c D → Measurable c → (∀ z, l ≤ c z ∧ c z ≤ M) →
      let v := continuousRepresentative w
      Continuous v ∧ v =ᵐ[volume] w ∧ WeakSpatialGradient v D ∧
        ∀ x₀ : ℂ, ∀ R > 0, ∀ x ∈ closedBall x₀ R, ∀ y ∈ closedBall x₀ R,
          |v x-v y| ≤ C*(dist x y/R)^α*Real.sqrt (diskEnergy D x₀ (5*R)) := by
  obtain ⟨θ,hθ,hc⟩ := dyadic_energy_contraction hl hM
  obtain ⟨C,hC,β,hβ,hdec⟩ := energyDecay hl hM
  let A := 2*meanConstant/(1-Real.sqrt θ)+2*meanConstant
  have hθ' := sqrt_lt_one_of_mem hθ
  have hA : 0 < A := by dsimp [A,meanConstant]; positivity
  let K := A*Real.sqrt C
  have hK : 0 < K := mul_pos hA (Real.sqrt_pos.mpr hC)
  let α := β/2
  have hα : 0 < α := half_pos hβ
  refine ⟨K,hK,α,hα,?_⟩
  intro w D c hw hcond hm hbounds
  have hdy : EnergyContracts D θ := hc hw hcond hm hbounds
  have he := hdec hw hcond hm hbounds
  let v := continuousRepresentative w
  have hae : v =ᵐ[volume] w := representative_ae hw hθ hdy
  have hos (x₀ : ℂ) (R : ℝ) (hr : 0 < R) (x : ℂ) (hx : x ∈ closedBall x₀ R)
      (y : ℂ) (hy : y ∈ closedBall x₀ R) :
      |v x-v y| ≤ K*(dist x y/R)^α*Real.sqrt (diskEnergy D x₀ (5*R)) := by
    by_cases h : x = y
    · subst y; rw [sub_self,abs_zero]; positivity
    let d := dist x y
    have hd : 0 < d := dist_pos.mpr h
    have hdR : 2*d ≤ 4*R := by
      have hh := dist_triangle x x₀ y
      change dist x x₀ ≤ R at hx
      change dist y x₀ ≤ R at hy
      rw [dist_comm x₀ y] at hh
      dsimp [d]; linarith
    have hsub : closedBall x (4*R) ⊆ closedBall x₀ (5*R) := by
      intro z hz
      change dist z x ≤ 4*R at hz
      change dist x x₀ ≤ R at hx
      change dist z x₀ ≤ 5*R
      linarith [dist_triangle z x x₀]
    have h₁ := representative_oscillation hw hθ hdy x y
    have h₂ := he x (2*d) (4*R) (by positivity) hdR
    have h₃ : (2*d/(4*R))^β ≤ (d/R)^β :=
      Real.rpow_le_rpow (by positivity) (by field_simp [hr.ne']; nlinarith) hβ.le
    have h₄ : diskEnergy D x (2*d) ≤ C*(d/R)^β*diskEnergy D x₀ (5*R) :=
      h₂.trans (mul_le_mul (mul_le_mul_of_nonneg_left h₃ hC.le) (diskEnergy_subset hw hsub)
        (diskEnergy_nonneg ..) (by positivity))
    have hpow : Real.sqrt ((d/R)^β) = (d/R)^α := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity)]
      congr 1; dsimp [α]; ring
    have hs := Real.sqrt_le_sqrt h₄
    rw [Real.sqrt_mul (by positivity),Real.sqrt_mul hC.le,hpow] at hs
    exact h₁.trans ((mul_le_mul_of_nonneg_left hs hA.le).trans_eq (by dsimp only [K,d,A]; ring))
  have cv : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro x
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hlim : Tendsto (fun y : ℂ => (dist y x)^α) (𝓝 x) (𝓝 0) := by
      have hh := ((continuous_id.dist (continuous_const (y := x))).rpow_const (fun _ => Or.inr hα.le)).tendsto x
      simpa only [id_eq,dist_self,Real.zero_rpow hα.ne'] using hh
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ (by
      simpa only [mul_zero,zero_mul] using (hlim.const_mul K).mul_const (Real.sqrt (diskEnergy D x (5*1))))
    filter_upwards [closedBall_mem_nhds x one_pos] with y hy
    simpa only [Real.dist_eq,div_one] using hos x 1 one_pos y hy x (mem_closedBall_self zero_le_one)
  have hv : WeakSpatialGradient v D := by
    refine ⟨fun S hS => ⟨((hw.1 S hS).1.ae_eq (ae_restrict_of_ae hae.symm)),(hw.1 S hS).2⟩,?_⟩
    intro φ hφ
    have hpair (e : ℂ) : (∫ z, v z*spatialD e φ z) = ∫ z,w z*spatialD e φ z :=
      integral_congr_ae (hae.mul (EventuallyEq.rfl : spatialD e φ =ᵐ[volume] spatialD e φ))
    simpa only [hpair] using hw.2 φ hφ
  exact ⟨cv,hae,hv,hos⟩

end Muskat.Two
