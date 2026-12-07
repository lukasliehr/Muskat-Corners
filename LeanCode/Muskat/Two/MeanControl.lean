module

public import Muskat.Two.EnergyDecay

@[expose] public section

/-! Dyadic energy decay and comparisons of disk means. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

def EnergyContracts (D : ℂ → ℂ) (θ : ℝ) : Prop :=
  ∀ c : ℂ, ∀ R > 0, diskEnergy D c R ≤ θ*diskEnergy D c (2*R)

theorem diskEnergy_nonneg (D : ℂ → ℂ) (c : ℂ) (R : ℝ) : 0 ≤ diskEnergy D c R := integral_nonneg (energyDensity_nonneg D)

theorem diskEnergy_subset {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D) {x y : ℂ} {r R : ℝ}
    (h : closedBall x r ⊆ closedBall y R) : diskEnergy D x r ≤ diskEnergy D y R :=
  setIntegral_mono_set (local_energy_integrable (hw.1 _ (isCompact_closedBall _ _)).2)
    (.of_forall (energyDensity_nonneg D)) (.of_forall h)

def dyadicRadius (r : ℝ) (n : ℕ) := r*(1/2 : ℝ)^n

theorem dyadicRadius_succ (r : ℝ) (n : ℕ) : dyadicRadius r (n+1) = dyadicRadius r n/2 := by
  dsimp [dyadicRadius]; rw [pow_succ]; ring

theorem EnergyContracts.dyadic {D : ℂ → ℂ} {θ : ℝ} (hθ : 0 < θ) (hdecay : EnergyContracts D θ)
    (c : ℂ) {R : ℝ} (hR : 0 < R) (n : ℕ) :
    diskEnergy D c (dyadicRadius R n) ≤ θ^n*diskEnergy D c R := by
  induction n with
  | zero => simp [dyadicRadius]
  | succ n ih =>
    have hp : 0 < dyadicRadius R (n+1) := by dsimp [dyadicRadius]; positivity
    have hh := hdecay c _ hp
    rw [show 2*dyadicRadius R (n+1) = dyadicRadius R n by rw [dyadicRadius_succ]; ring] at hh
    exact hh.trans ((mul_le_mul_of_nonneg_left ih hθ.le).trans_eq (by rw [pow_succ]; ring))

/-- The dyadic factor yields a power at every radius, not just at dyadic
subsequences. The constants depend only on the ellipticity ratio. -/
theorem energyDecay {l M : ℝ} (hl : 0 < l) (hM : 0 < M) :
    ∃ C > 0, ∃ β : ℝ, 0 < β ∧ ∀ {w : ℂ → ℝ} {D : ℂ → ℂ} {c : ℂ → ℝ},
      WeakSpatialGradient w D → ConductiveGradient c D → Measurable c → (∀ z, l ≤ c z ∧ c z ≤ M) →
      ∀ p : ℂ, ∀ r R : ℝ, 0 < r → r ≤ R → diskEnergy D p r ≤ C*(r/R)^β*diskEnergy D p R := by
  obtain ⟨θ,hθ,hc⟩ := dyadic_energy_contraction hl hM
  let β := Real.log θ/Real.log (1/2)
  have hlθ := Real.log_neg hθ.1 hθ.2
  have hlog : Real.log (1/2) < 0 := Real.log_neg (by norm_num) (by norm_num)
  have hβ : 0 < β := div_pos_of_neg_of_neg hlθ hlog
  have he : (1/2:ℝ)^β = θ := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    dsimp [β]; rw [mul_div_cancel₀ _ hlog.ne,Real.exp_log hθ.1]
  refine ⟨θ⁻¹,inv_pos.mpr hθ.1,β,hβ,?_⟩
  intro w D c hw hcond hm hbounds p r R hr hR
  have hdec : EnergyContracts D θ := hc hw hcond hm hbounds
  have hRp := hr.trans_le hR
  obtain ⟨n,ha,hb⟩ := exists_nat_pow_near_of_lt_one (div_pos hr hRp) ((div_le_one hRp).mpr hR)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num : (1/2:ℝ) < 1)
  have hsub : r ≤ dyadicRadius R n := by simpa only [dyadicRadius,mul_comm R] using (div_le_iff₀ hRp).mp hb
  have hpow (m : ℕ) : ((1/2:ℝ)^m)^β = θ^m := by
    rw [← Real.rpow_natCast (1/2:ℝ),← Real.rpow_mul (by norm_num),mul_comm (m:ℝ),
      Real.rpow_mul (by norm_num),he,Real.rpow_natCast]
  have hh := Real.rpow_le_rpow (by positivity : 0 ≤ (1/2:ℝ)^(n+1)) ha.le hβ.le
  rw [hpow,pow_succ] at hh
  have hfin : θ^n ≤ θ⁻¹*(r/R)^β := by rw [inv_mul_eq_div,le_div_iff₀ hθ.1]; exact hh
  exact (diskEnergy_mono hw p hsub).trans ((hdec.dyadic hθ.1 p hRp n).trans
    (mul_le_mul_of_nonneg_right hfin (diskEnergy_nonneg D p R)))

theorem diskMean_compare_ratio {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {x y : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hsub : closedBall y r ⊆ closedBall x R)
    : |diskMean w y r-diskMean w x R| ≤ (Real.sqrt (32/Real.pi)*(R/r))*Real.sqrt (diskEnergy D x R) := by
  let K := closedBall y r
  let B := closedBall x R
  let μ := (volume : Measure ℂ).restrict K
  let A := volume.real K
  let m := diskMean w x R
  have hA : A = r^2*Real.pi := by simp [A,K,measureReal_def,Complex.volume_closedBall,ENNReal.toReal_ofReal hr.le]
  have hp : 0 < A := hA ▸ mul_pos (sq_pos_of_pos hr) Real.pi_pos
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
  have hν : μ.real univ = A := measureReal_restrict_apply_univ _
  have hid {K : Set ℂ} (hK : IsCompact K) : IntegrableOn (fun z => (w z-m)^2) K := by
    letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
    exact ((hw.1 K hK).1.sub (memLp_const m)).integrable_sq
  have hI : MemLp (fun z => w z-m) 2 μ := (hw.1 K (isCompact_closedBall _ _)).1.sub (memLp_const m)
  have hh := finiteMeasure_cauchy (show 0<μ.real univ from hν ▸ hp) (hI.integrable (by norm_num)) hI.integrable_sq
  have hL : Integrable w μ := (hw.1 K (isCompact_closedBall _ _)).1.integrable (by norm_num)
  rw [integral_sub hL (integrable_const m),integral_const,hν,smul_eq_mul] at hh
  have hmono : (∫ z in K,(w z-m)^2) ≤ ∫ z in B,(w z-m)^2 :=
    setIntegral_mono_set (hid (isCompact_closedBall _ _)) (.of_forall fun _ => sq_nonneg _) (.of_forall hsub)
  have hpo := hw.diskPoincare x hR
  change (∫ z in B,(w z-m)^2) ≤ 32*R^2*diskEnergy D x R at hpo
  have hsmall := hmono.trans hpo
  have hcompare : (diskMean w y r-m)^2 ≤ (32/Real.pi)*(R/r)^2*diskEnergy D x R := by
    have h₀ := hh.trans (mul_le_mul_of_nonneg_left hsmall hp.le)
    have hq : (∫ z,w z ∂μ) = diskMean w y r*A := (div_mul_cancel₀ _ hp.ne').symm
    rw [hq] at h₀
    rw [show diskMean w y r*A-A*m = (diskMean w y r-m)*A by ring,mul_pow] at h₀
    apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hp)).mp
    apply h₀.trans_eq
    rw [hA]
    field_simp [Real.pi_ne_zero,hr.ne']
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs,mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (diskEnergy_nonneg ..)]
  exact hcompare

theorem diskMean_compare {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D)
    {x y : ℂ} {r R : ℝ} (hr : 0 < r) (hR : 0 < R) (hsub : closedBall y r ⊆ closedBall x R)
    (hscale : R ≤ 2*r) :
    |diskMean w y r-diskMean w x R| ≤ (Real.sqrt (32/Real.pi)*2)*Real.sqrt (diskEnergy D x R) := by
  apply (diskMean_compare_ratio hw hr hR hsub).trans
  gcongr
  exact (div_le_iff₀ hr).mpr hscale

end Muskat.Two
