module

public import Muskat.Two.Annuli
public import Muskat.Two.CenterLipschitz

@[expose] public section

/-! Global-in-time moving frames for the explicit logarithmic stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology NNReal

namespace Muskat.Two

theorem affineDrift_const_bound (c H : ℝ) :
    ‖affineDrift c (fun _ => H)‖ ≤ |c| * (4*Real.pi) := by
  have hb (h : ℝ) (hh : |h| ≤ 2) : ‖affineDrift c (fun _ => h)‖ ≤ |c| * (4*Real.pi) := by
    have hzero : affineDrift c (fun _ => 0) = 0 := by
      simp [affineDrift, driftDensity, stripSource]
    have h := affineDrift_lipschitz (g := fun _ => h) (f := fun _ => 0)
      continuous_const continuous_const (fun _ => le_rfl) (fun _ => le_rfl)
      (δ := 2) (fun _ => by simpa using hh) c
    rw [hzero,sub_zero] at h
    convert h using 1; ring
  by_cases hH : |H| ≤ 2
  · exact hb H hH
  let R := |H|/2
  have hR : 1 < R := by dsimp [R]; linarith
  have hR' : R < |H| := by dsimp [R]; linarith
  let f := fun _ : ℝ => H
  let A := annularKernel 1 R
  let D := below fun _ => 0
  have hD : MeasurableSet D := (Proof.isOpen_below continuous_const).measurableSet
  have hA : Integrable A := integrable_annularKernel zero_lt_one
  have hi (r : ℝ) (hr : 0 < r) := integrable_scaleDensity (g := f) (H := |H|) continuous_const
    (fun _ => le_rfl) hr
  have hs (ζ : ℂ) : scaleDensity f 1 ζ - scaleDensity f R ζ =
      (if 0 < H then A ζ else 0) - D.indicator A ζ := by
    by_cases h1 : 1 < ‖ζ‖
    · by_cases h2 : R < ‖ζ‖
      · simp [scaleDensity,A,annularKernel,h1,h2,h2.not_ge,Set.indicator]
      · have hζ := (Complex.abs_im_le_norm ζ).trans_lt ((le_of_not_gt h2).trans_lt hR')
        have hmem : ‖ζ‖ ∈ Ioc 1 R := ⟨h1,le_of_not_gt h2⟩
        by_cases h : 0 < H
        · rw [abs_of_pos h] at hζ
          have hf : ζ ∈ below f := (le_abs_self ζ.im).trans_lt hζ
          by_cases h0 : ζ ∈ D <;>
            simp [scaleDensity,stripSource,A,annularKernel,h1,h2,hmem,h,hf,D] at h0 ⊢ <;> simp [h0,annularKernel,hmem]
        · have hh := abs_nonneg H
          rw [abs_of_nonpos (le_of_not_gt h)] at hζ
          have hhi : H < ζ.im := by linarith [(abs_lt.mp hζ).1]
          have hf : ζ ∉ below f := hhi.not_gt
          by_cases h0 : ζ ∈ D <;>
            simp [scaleDensity,stripSource,A,h1,h2,h,hf,D,div_eq_mul_inv] at h0 ⊢ <;> simp [h0,annularKernel,hmem]
    · have h2 : ¬ R < ‖ζ‖ := fun hh => h1 (hR.trans hh)
      simp [scaleDensity,A,annularKernel,h1,h2,Set.indicator]
  have hsint : (∫ ζ, scaleDensity f 1 ζ) = ∫ ζ, scaleDensity f R ζ := by
    apply sub_eq_zero.mp
    rw [← integral_sub (hi 1 zero_lt_one) (hi R (zero_lt_one.trans hR))]
    simp_rw [hs]
    by_cases hh : 0 < H
    · simp only [hh,if_true,integral_sub hA (hA.indicator hD),integral_indicator hD]
      rw [show (∫ ζ, A ζ) = 0 from annularKernel_integral_zero _ _,
        show (∫ ζ in D, A ζ) = 0 from annularKernel_flatIntegral zero_lt_one, sub_self]
    · simp only [hh,if_false,zero_sub,integral_neg,integral_indicator hD]
      rw [show (∫ ζ in D, A ζ) = 0 from annularKernel_flatIntegral zero_lt_one,neg_zero]
  have hc : affineDrift c f = centeredDrift c f 0 R := by
    simpa only [affineDrift,centeredDrift,f,Complex.zero_im,sub_zero,driftDensity,scaleDensity] using
      congrArg (fun z : ℂ => (c:ℂ)*z) hsint
  change ‖affineDrift c f‖ ≤ _
  rw [hc,centeredDrift_eq_rescaled _ _ _ (zero_lt_one.trans hR)]
  have h2 : |H / R| ≤ 2 := by
    rw [abs_div,abs_of_pos (zero_lt_one.trans hR)]
    exact (div_le_iff₀ (zero_lt_one.trans hR)).mpr (by dsimp [R]; linarith)
  simpa [f] using hb (H/R) h2

/-- Bounded graph heights give a drift-speed bound uniform even over
unbounded center locations. The flat height contribution saturates once the
intervening centered half-annulus is complete. -/
theorem centeredDrift_bound {g : ℝ → ℝ} (hg : Continuous g) {H r : ℝ} (hH : ∀ x, |g x| ≤ H)
    (c : ℝ) (hr : 0 < r) (z : ℂ) :
    ‖centeredDrift c g z r‖ ≤ |c| * (2*Real.pi*(H/r+2)) := by
  let G (x : ℝ) := (g (z.re+r*x)-z.im)/r
  let h := -z.im/r
  have hG : Continuous G := by unfold G; fun_prop
  have hb (x : ℝ) : |G x| ≤ (H+|z.im|)/r := by
    dsimp [G]
    rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add_left (hH _) _)) hr.le
  have hd (x : ℝ) : |G x-h| ≤ H/r := by
    dsimp [G,h]
    rw [← sub_div,sub_neg_eq_add,sub_add_cancel,abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right (hH _) hr.le
  have hh := affineDrift_lipschitz hG (f := fun _ => h) continuous_const hb (fun _ => le_rfl) hd c
  rw [centeredDrift_eq_rescaled _ _ _ hr]
  change ‖affineDrift c G‖ ≤ _
  have hn := norm_le_norm_sub_add (affineDrift c G) (affineDrift c (fun _ => h))
  linarith [affineDrift_const_bound c h]

/-- From ℓₓ−iℓᵧ the frame moves at −ℓᵧ+iℓₓ. -/
def frameVelocity (c : ℝ) (g : ℝ → ℝ) (r : ℝ) (z : ℂ) : ℂ :=
  Complex.I * star (centeredDrift c g z r)

theorem frameVelocity_lipschitz {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {H : ℝ} (hH : ∀ x, |g x| ≤ H) (c : ℝ) {r : ℝ} (hr : 0 < r) :
    LipschitzWith (|c| * (2*Real.pi*((L:ℝ)+1))/r).toNNReal (frameVelocity c g r) := by
  apply LipschitzWith.of_dist_le_mul
  intro z v
  rw [Real.coe_toNNReal _ (by positivity),dist_eq_norm,dist_eq_norm,frameVelocity,frameVelocity,
    ← mul_sub,← star_sub,norm_mul,Complex.norm_I,one_mul,norm_star]
  exact centeredDrift_space hg hH c hr z v

/-- The scale-r frame solves the ordinary differential equation on the full
closed interval from any starting time, with the appropriate relative
derivatives at both temporal endpoints. -/
theorem movingCenter {a b : ℝ} (S : TwoFluid (Icc a b)) (t₀ : Icc a b) (z₀ : ℂ)
    (c : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ γ : ℝ → ℂ, γ t₀ = z₀ ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt γ (frameVelocity c (S.f t) r (γ t)) (Icc a b) t := by
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  let K := (|c| * (2*Real.pi*((L:ℝ)+1))/r).toNNReal
  let M := (|c| * (2*Real.pi*(H/r+2))).toNNReal
  let d := (b-a).toNNReal
  have hab := t₀.2.1.trans t₀.2.2
  have hp : IsPicardLindelof (fun t => frameVelocity c (S.f t) r) t₀ z₀ (M*d) 0 M K := by
    constructor
    · intro t ht
      exact (frameVelocity_lipschitz (hL _ ht) (hH _ ht) c hr).lipschitzOnWith
    · intro z _
      apply continuousOn_iff_continuous_restrict.mpr
      exact continuous_const.mul (continuous_centeredDrift S c z hr).star
    · intro t ht z _
      rw [frameVelocity,norm_mul,Complex.norm_I,one_mul,norm_star]
      exact (centeredDrift_bound (hL t ht).continuous (hH t ht) c hr z).trans (Real.le_coe_toNNReal _)
    · rw [NNReal.coe_mul,NNReal.coe_zero,sub_zero,show (d:ℝ) = b-a from Real.coe_toNNReal _ (sub_nonneg.mpr hab)]
      apply mul_le_mul_of_nonneg_left _ M.2
      exact max_le (by linarith [t₀.2.1]) (by linarith [t₀.2.2])
  exact hp.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

theorem gronwallBound_one_le {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound 0 K ε 1 ≤ ε * Real.exp K := by
  by_cases hk : K = 0
  · simp [gronwallBound,hk]
  · have hp : 0 < K := lt_of_le_of_ne hK (Ne.symm hk)
    have hh := Real.one_sub_le_exp_neg K
    rw [Real.exp_neg,← one_div,le_div_iff₀ (Real.exp_pos K)] at hh
    simp only [gronwallBound, hk, if_false, zero_mul, zero_add,mul_one]
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    nlinarith [mul_le_mul_of_nonneg_left hh hε]

/-- Comparison of two moving frames started at the same spacetime point.
Parameterizing the segment from s to t by [0,1] covers both time directions. -/
theorem movingCenter_comparison {a b : ℝ} (S : TwoFluid (Icc a b)) (c : ℝ)
    {r R : ℝ} (hr : 0 < r) (hR : r ≤ R) {L : ℝ≥0}
    (hL : ∀ t ∈ Icc a b, LipschitzWith L (S.f t))
    {γ Γ : ℝ → ℂ}
    (hγ : ∀ t ∈ Icc a b, HasDerivWithinAt γ (frameVelocity c (S.f t) r (γ t)) (Icc a b) t)
    (hΓ : ∀ t ∈ Icc a b, HasDerivWithinAt Γ (frameVelocity c (S.f t) R (Γ t)) (Icc a b) t)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hst : γ s = Γ s) :
    dist (γ t) (Γ t) ≤ |t-s| * (|c| * (2 * volume.real (Metric.ball (0 : ℂ) 1) * Real.log (R/r))) *
      Real.exp (|t-s| * (|c| * (2*Real.pi*((L:ℝ)+1))/R)) := by
  obtain ⟨H,hH⟩ := S.bounded
  let d := t-s
  let T (u : ℝ) := s+u*d
  let C := |c| * (2 * volume.real (Metric.ball (0 : ℂ) 1) * Real.log (R/r))
  let K := |c| * (2*Real.pi*((L:ℝ)+1))/R
  have hRp := hr.trans_le hR
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hC : 0 ≤ C := by
    have := Real.log_nonneg ((one_le_div hr).mpr hR)
    dsimp [C]; positivity
  have hT : MapsTo T (Icc 0 1) (Icc a b) := by
    intro u hu
    change a ≤ s+u*(t-s) ∧ s+u*(t-s) ≤ b
    constructor
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr ht.1),
        mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.1)]
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr hs.2)]
  let V (R u : ℝ) (z : ℂ) := d • frameVelocity c (S.f (T u)) R z
  have htime (u : ℝ) : HasDerivAt T d u := by
    simpa [T] using ((hasDerivAt_id u).mul_const d).const_add s
  have hpath {R : ℝ} {β : ℝ → ℂ}
      (h : ∀ t ∈ Icc a b, HasDerivWithinAt β (frameVelocity c (S.f t) R (β t)) (Icc a b) t)
      (u : ℝ) (hu : u ∈ Icc 0 1) :
      HasDerivWithinAt (β ∘ T) (V R u (β (T u))) (Icc 0 1) u :=
    (h _ (hT hu)).scomp u (htime u).hasDerivWithinAt hT
  have hbound := dist_le_of_approx_trajectories_ODE_of_mem
    (v := V R) (s := fun _ => univ) (K := (|d| * K).toNNReal)
    (f := γ ∘ T) (f' := fun u => V r u (γ (T u))) (g := Γ ∘ T) (g' := fun u => V R u (Γ (T u)))
    (εf := |d| * C) (εg := 0) (δ := 0) (a := 0) (b := 1)
    (by
      intro u hu
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro z v
      have h := (frameVelocity_lipschitz (hL _ (hT (Ico_subset_Icc_self hu)))
        (hH _ (hT (Ico_subset_Icc_self hu))) c hRp).dist_le_mul z v
      change _ ≤ (K.toNNReal : ℝ)*dist z v at h
      rw [Real.coe_toNNReal _ hK] at h
      dsimp only [V]
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,← dist_eq_norm,
        Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hK),mul_assoc]
      exact mul_le_mul_of_nonneg_left h (abs_nonneg _))
    (fun u hu => (hpath hγ u hu).continuousWithinAt)
    (fun u hu => (hpath hγ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
    (by
      intro u hu
      dsimp only [V,Function.comp_apply,frameVelocity]
      rw [dist_eq_norm,← smul_sub,norm_smul,Real.norm_eq_abs,← mul_sub,← star_sub,norm_mul,
        Complex.norm_I,one_mul,norm_star]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have ht' := hT (Ico_subset_Icc_self hu)
      exact centeredDrift_radius (hL _ ht').continuous (hH _ ht') hr hR c _)
    (fun _ _ => mem_univ _)
    (fun u hu => (hpath hΓ u hu).continuousWithinAt)
    (fun u hu => (hpath hΓ u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu))
    (fun _ _ => (dist_self _).le) (fun _ _ => mem_univ _) (by simp [T,hst])
    1 (by simp)
  have he : T 1 = t := by dsimp [T,d]; ring
  simp only [Function.comp_apply,he,add_zero,sub_zero,
    Real.coe_toNNReal _ (mul_nonneg (abs_nonneg _) hK)] at hbound
  exact hbound.trans (gronwallBound_one_le (mul_nonneg (abs_nonneg _) hK) (mul_nonneg (abs_nonneg _) hC))

end Muskat.Two
