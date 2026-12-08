import Muskat.Two.GraphMoment

/-! Integration of the weak graph law, including both endpoints of the
time interval. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

private def timeWindow (s u N t : ℝ) :=
  Real.smoothTransition (N*(t-s)) - Real.smoothTransition (N*(t-u))

private theorem timeWindow_smooth (s u N : ℝ) : ContDiff ℝ ∞ (timeWindow s u N) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))

private theorem timeWindow_deriv (s u N t : ℝ) :
    deriv (timeWindow s u N) t =
      N*transitionDensity (N*(t-s)) - N*transitionDensity (N*(t-u)) := by
  have hd (a : ℝ) : HasDerivAt (fun v => Real.smoothTransition (N*(v-a))) (N*transitionDensity (N*(t-a))) t := by
    have hh := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by decide)
      (N*(t-a))).hasDerivAt.comp t (((hasDerivAt_id t).sub_const a).const_mul N)
    simpa only [id,Function.comp_def,mul_one,transitionDensity,mul_comm (deriv _ _)] using hh
  exact ((hd s).sub (hd u)).deriv

private theorem timeWindow_support {s u N : ℝ} (hsu : s ≤ u) (hN : 0 < N) :
    tsupport (timeWindow s u N) ⊆ Icc s (u+1/N) := by
  apply closure_minimal _ isClosed_Icc
  intro t ht
  by_contra hn
  by_cases hh : t < s
  · have h₁ : N*(t-s) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (by linarith)
    have h₂ : N*(t-u) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hN.le (by linarith)
    exact ht (by simp [timeWindow,Real.smoothTransition.zero_of_nonpos h₁,Real.smoothTransition.zero_of_nonpos h₂])
  · have h := lt_of_not_ge (fun h => hn ⟨le_of_not_gt hh,h⟩)
    have h₁ : 1 ≤ N*(t-u) := by
      have hh := (div_le_iff₀ hN).mp (show 1/N ≤ t-u by linarith)
      linarith
    have h₂ : 1 ≤ N*(t-s) := by nlinarith
    exact ht (by simp [timeWindow,Real.smoothTransition.one_of_one_le h₁,Real.smoothTransition.one_of_one_le h₂])

private theorem shiftedDensity_tendsto {F : ℝ → ℝ} (hF : Continuous F)
    {C : ℝ} (hC : ∀ t, ‖F t‖ ≤ C) (s : ℝ) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, ((n+1:ℝ)*transitionDensity ((n+1:ℝ)*(t-s)))*F t) atTop (𝓝 (F s)) := by
  let R (n : ℕ) : ℝ := n+1
  have hp (n) : 0 < R n := by dsimp [R]; positivity
  let K (n : ℕ) (v : ℝ) := transitionDensity v * F (s+v/R n)
  have he (n : ℕ) : (∫ t : ℝ, (R n * transitionDensity (R n*(t-s)))*F t) = ∫ v, K n v := by
    have h (t) : (R n*transitionDensity (R n*(t-s)))*F t = R n*K n (R n*(t-s)) := by
      dsimp only [K]; rw [mul_div_cancel_left₀ _ (hp n).ne']; rw [show s+(t-s) = t by ring]; ring
    simp_rw [h]
    rw [integral_const_mul,integral_sub_right_eq_self (fun v => K n (R n*v))]
    have hscale := volume.integral_comp_smul_of_nonneg (K n) (R n) (hR := (hp n).le)
    simp only [smul_eq_mul,Module.finrank_self,pow_one] at hscale
    rw [hscale,← mul_assoc,mul_inv_cancel₀ (hp n).ne',one_mul]
  have hi := transitionDensity_continuous.integrable_of_hasCompactSupport (μ := volume) transitionDensity_compact
  have ht := tendsto_integral_of_dominated_convergence (μ := volume) (F := K)
    (f := fun v => transitionDensity v *F s) (fun v => ‖transitionDensity v‖*C)
    (fun n => (transitionDensity_continuous.mul (hF.comp (continuous_const.add (continuous_id.div_const _)))).aestronglyMeasurable)
    (hi.norm.mul_const C)
    (fun n => .of_forall fun v => by
      dsimp only [K]
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC _) (norm_nonneg _))
    (by
      apply Eventually.of_forall
      intro v
      have hh : Tendsto (fun n => v/R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hh' := hh.const_add s
      rw [add_zero] at hh'
      exact (hF.continuousAt.tendsto.comp hh').const_mul _)
  change Tendsto (fun n => ∫ t : ℝ, (R n*transitionDensity (R n*(t-s)))*F t) _ _
  simp_rw [he]
  simpa only [integral_mul_const,transitionDensity_integral,one_mul] using ht

private theorem window_tendsto_indicator (s u t : ℝ) (hsu : s ≤ u) :
    Tendsto (fun n : ℕ => timeWindow s u (n+1) t) atTop (𝓝 ((Ioc s u).indicator (fun _ => (1:ℝ)) t)) := by
  have hh (v : ℝ) : ∀ᶠ n : ℕ in atTop, Real.smoothTransition ((n+1 : ℝ)*(t-v)) =
      (if v < t then 1 else 0) := by
    by_cases h : v < t
    · have hlim : Tendsto (fun n : ℕ => (n+1:ℝ)*(t-v)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const (sub_pos.mpr h)
      filter_upwards [hlim.eventually_ge_atTop 1] with n hn
      simp [h,Real.smoothTransition.one_of_one_le hn]
    · apply Eventually.of_forall
      intro n
      simp [h,Real.smoothTransition.zero_of_nonpos (mul_nonpos_of_nonneg_of_nonpos
        (by positivity : 0 ≤ (n+1:ℝ)) (sub_nonpos.mpr (le_of_not_gt h)))]
  apply tendsto_const_nhds.congr'
  filter_upwards [hh s,hh u] with n hs hu
  simp only [timeWindow,hs,hu]
  by_cases h₁ : s < t <;> by_cases h₂ : u < t <;> simp [h₁,h₂,Set.indicator]
  all_goals grind

/-- A continuous height moment with the weak derivative −G has the
integrated flux law throughout the open interval. -/
private theorem window_integral_law {a b : ℝ} {F G : ℝ → ℝ}
    (hF : Continuous F) (hG : Continuous G) {C : ℝ} (hC : ∀ t, ‖F t‖ ≤ C)
    (hweak : ∀ τ : ℝ → ℝ, IsTestOn (interior (Icc a b)) τ →
      (∫ t, deriv τ t *F t) = ∫ t, τ t *G t)
    {s u : ℝ} (hs : s ∈ Ioo a b) (hu : u ∈ Ioo a b) (hsu : s ≤ u) :
    F s - F u = ∫ t in Ioc s u, G t := by
  let R (n : ℕ) : ℝ := n+1
  have hp (n) : 0 < R n := by dsimp [R]; positivity
  let W (n : ℕ) := timeWindow s u (R n)
  have hε : Tendsto (fun n => 1/R n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hW : ∀ᶠ n : ℕ in atTop, IsTestOn (interior (Icc a b)) (W n) := by
    filter_upwards [hε.eventually_lt_const (sub_pos.mpr hu.2)] with n hn
    have hsub := timeWindow_support hsu (hp n)
    exact ⟨timeWindow_smooth ..,isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) hsub,
      hsub.trans (by rw [interior_Icc]; intro t ht; exact ⟨hs.1.trans_le ht.1,by linarith [ht.2]⟩)⟩
  have hi (n : ℕ) (v : ℝ) : Integrable (fun t : ℝ => (R n*transitionDensity (R n*(t-v)))*F t) := by
    have hc := ((continuous_const (y := R n)).mul (transitionDensity_continuous.comp
      ((continuous_const (y := R n)).mul (continuous_id.sub (continuous_const (y := v)))))).mul hF
    apply Continuous.integrable_of_hasCompactSupport hc
    let e := (Homeomorph.addRight (-v)).trans (Homeomorph.smul (Units.mk0 (R n) (hp n).ne'))
    have hh : HasCompactSupport (fun t : ℝ => transitionDensity (R n*(t-v))) := transitionDensity_compact.comp_homeomorph e
    exact hh.mul_left.mul_right
  have hleft := (shiftedDensity_tendsto hF hC s).sub (shiftedDensity_tendsto hF hC u)
  have hleft' : Tendsto (fun n => ∫ t, deriv (W n) t *F t) atTop (𝓝 (F s - F u)) := by
    apply hleft.congr
    intro n
    simp only [W,timeWindow_deriv,sub_mul,integral_sub (hi n s) (hi n u),R]
  let J := Icc s (u+1)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hmajor := ((hG.norm.continuousOn.integrableOn_compact (μ := volume) (isCompact_Icc (a := s) (b := u+1))).integrable_indicator hJ).const_mul 2
  have hright := tendsto_integral_of_dominated_convergence (μ := volume)
    (F := fun n t => W n t*G t) (f := (Ioc s u).indicator G) (fun t => 2 * J.indicator (fun y => ‖G y‖) t)
    (fun n => ((timeWindow_smooth s u _).continuous.mul hG).aestronglyMeasurable) hmajor
    (fun n => .of_forall fun t => by
      by_cases ht : t ∈ J
      · rw [indicator_of_mem ht,norm_mul]
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [W,timeWindow]
        apply (norm_sub_le ..).trans
        simp only [Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg _)]
        linarith [Real.smoothTransition.le_one (R n*(t-s)),Real.smoothTransition.le_one (R n*(t-u))]
      · have hz : t ∉ tsupport (W n) := by
          intro h
          have hh := timeWindow_support hsu (hp n) h
          apply ht ⟨hh.1,?_⟩
          have hR : 1 ≤ R n := by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
          linarith [hh.2,one_div_le_one_div_of_le zero_lt_one hR]
        simp [image_eq_zero_of_notMem_tsupport hz,ht])
    (.of_forall fun t => by
      have h := (window_tendsto_indicator s u t hsu).mul_const (G t)
      by_cases hz : t ∈ Ioc s u <;> simpa [hz,W,R] using h)
  rw [integral_indicator measurableSet_Ioc] at hright
  exact tendsto_nhds_unique (hleft'.congr' (hW.mono fun n hn => hweak _ hn)) hright

/-- The moment of each fixed compact spatial test is differentiable relative
to the whole time interval. The endpoint derivatives are one-sided. -/
theorem timeMoment_of_weak {a b : ℝ} (hab : a < b) {F₀ G₀ : ℝ → ℝ}
    (cF₀ : ContinuousOn F₀ (Icc a b)) (cG₀ : ContinuousOn G₀ (Icc a b))
    (hweak₀ : ∀ (τ : ℝ → ℝ), IsTestOn (interior (Icc a b)) τ →
      (∫ t in Icc a b, deriv τ t*F₀ t) = ∫ t in Icc a b,τ t*G₀ t)
    {t : ℝ} (ht : t ∈ Icc a b) : HasDerivWithinAt F₀ (-G₀ t) (Icc a b) t := by
  let I := Icc a b
  let proj := projIcc a b hab.le
  let F (t : ℝ) := F₀ (proj t)
  let G (t : ℝ) := G₀ (proj t)
  have hcF : Continuous F := cF₀.restrict.comp (continuous_projIcc (h := hab.le))
  have hcG : Continuous G := cG₀.restrict.comp (continuous_projIcc (h := hab.le))
  have hF (v) (hv : v ∈ I) : F v = F₀ v := by simp [F,proj,projIcc_of_mem hab.le hv]
  have hG (v) (hv : v ∈ I) : G v = G₀ v := by simp [G,proj,projIcc_of_mem hab.le hv]
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn cF₀
  have hbound (v) : ‖F v‖ ≤ C := hC _ (proj v).2
  have hweak (τ : ℝ → ℝ) (hτ : IsTestOn (interior (Icc a b)) τ) :
      (∫ t, deriv τ t *F t) = ∫ t, τ t*G t := by
    have hh := hweak₀ τ hτ
    have he (f g : ℝ → ℝ) (hs : tsupport f ⊆ I) :
        (∫ t, f t*g t) = ∫ t in I, f t*g t := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro t ht
      rw [image_eq_zero_of_notMem_tsupport (fun h => ht (hs h)),zero_mul]
    rw [he _ _ ((tsupport_deriv_subset.trans hτ.2.2).trans interior_subset),
      he _ _ (hτ.2.2.trans interior_subset)]
    rw [setIntegral_congr_fun measurableSet_Icc (fun t ht => congrArg (deriv τ t * ·) (hF t ht)),
      setIntegral_congr_fun measurableSet_Icc (fun t ht => congrArg (τ t * ·) (hG t ht))]
    exact hh
  let m := (a+b)/2
  have hm : m ∈ Ioo a b := ⟨by dsimp [m]; linarith,by dsimp [m]; linarith⟩
  let Q (v : ℝ) := F m - ∫ s in m..v, G s
  have hQ (v) : HasDerivAt Q (-G v) v := by
    simpa only [zero_sub] using (intervalIntegral.integral_hasDerivAt_right (hcG.intervalIntegrable ..)
      hcG.stronglyMeasurable.stronglyMeasurableAtFilter hcG.continuousAt).const_sub (F m)
  have hin : EqOn F Q (Ioo a b) := by
    intro v hv
    rcases le_total m v with hh | hh
    · have h := window_integral_law hcF hcG hbound hweak hm hv hh
      dsimp [Q]
      rw [intervalIntegral.integral_of_le hh]
      linarith
    · have h := window_integral_law hcF hcG hbound hweak hv hm hh
      dsimp [Q]
      rw [intervalIntegral.integral_symm,intervalIntegral.integral_of_le hh]
      linarith
  have heq := hin.closure hcF (continuous_iff_continuousAt.mpr fun v => (hQ v).continuousAt)
  rw [closure_Ioo hab.ne] at heq
  rw [← hG t ht]
  exact (hQ t).hasDerivWithinAt.congr (fun v hv => (hF v hv).symm.trans (heq hv))
    ((hF t ht).symm.trans (heq ht))

theorem graphMoment_hasDerivWithinAt {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b))
    (hμ : S.μLower = S.μUpper) {η : ℝ → ℝ} (hη : IsTestOn univ η)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt (heightMoment S.f η) (-fluxMoment S η t) (Icc a b) t :=
  timeMoment_of_weak hab (heightMoment_continuous S hη) (fluxMoment_continuous S hη)
    (fun _ hτ => weakGraphMoment hab.le S hμ hη hτ) ht

/-- The signed integrated trace law, with either temporal endpoint allowed. -/
theorem traceTransport {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b)) (hμ : S.μLower = S.μUpper)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    heightMoment S.f η t - heightMoment S.f η s = -(∫ u in s..t, fluxMoment S η u) := by
  have hI : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
  have hder (u) (hu : u ∈ uIcc s t) :=
    (graphMoment_hasDerivWithinAt hab S hμ hη (hI hu)).mono hI
  rw [← intervalIntegral.integral_neg]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right ((heightMoment_continuous S hη).mono hI)
  · intro u hu
    exact ((hder u ⟨hu.1.le,hu.2.le⟩).hasDerivAt (Icc_mem_nhds hu.1 hu.2)).hasDerivWithinAt
  · exact ((fluxMoment_continuous S hη).mono hI).neg.intervalIntegrable

end Muskat.Two
