module

public import Muskat.Two.NoSelectorInterval
public import Muskat.Two.CoordinateAmplitude
public import Muskat.Two.Candidates

@[expose] public section

/-! Scale-normalized trace profiles and their closed flux classes. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def cornerAmplitude {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : I) (x r : ℝ) :=
  coordinateAmplitude (hydraulicCoordinate S hμ t) (apex (S.f t) x) r

/-- The selected non-affine mode on the right ray, in the physical graph parametrization. -/
def SelectedTraceProfile {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : I) (x : ℝ) : Prop :=
  let M := cornerAmplitude S hμ t x
  let W := auxiliaryTrace S hμ t
  (∀ r > 0, 0 < M r) ∧ ∃ k ∈ Ioo (0:ℝ) 2, k ≠ 1 ∧ ∃ A : ℝ, A ≠ 0 ∧
    Tendsto (fun r : ℝ => M (r/2)/M r) (𝓝[>] 0) (𝓝 ((1/2:ℝ)^k)) ∧
    TendstoUniformlyOn (fun r y : ℝ => (W (x+r*y)-W x)/M r) (fun y : ℝ => A*y^k)
      (𝓝[>] 0) (Icc (1/2:ℝ) 3)

theorem sliceCoordinate_continuous {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : I) :
    Continuous (hydraulicCoordinate S hμ t) := Complex.equivRealProdCLM.symm.continuous.comp
      ((hydraulicState S hμ t).stream_cont.prodMk (hydraulicState S hμ t).conjugate_cont)

theorem amplitude_continuous_section {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (P r : ℝ) :
    Continuous (fun w : dissipationLevel S P × ℝ => cornerAmplitude S hμ w.1.1 w.2 r) := by
  let Z (w : dissipationLevel S P × ℝ) : ℂ := apex (S.f w.1.1) w.2
  have cf : Continuous (fun w : dissipationLevel S P × ℝ => S.f w.1.1 w.2) := (continuousHeight S).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc : Continuous Z := Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk cf)
  exact coordinateAmplitude_continuous (Φ := fun w : dissipationLevel S P × ℝ => hydraulicCoordinate S hμ w.1.1)
    ((hydraulicContinuousOnLevel S hμ P).comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)) hc continuous_const

theorem auxiliaryTrace_continuousOnLevel {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (P : ℝ) :
    Continuous (fun w : dissipationLevel S P × ℝ => auxiliaryTrace S hμ w.1.1 w.2) := by
  have hf : Continuous (fun w : dissipationLevel S P × ℝ => S.f w.1.1 w.2) := (continuousHeight S).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := (Complex.continuous_re.comp (hydraulicContinuousOnLevel S hμ P)).comp
    (continuous_fst.prodMk (Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk hf)))
  exact hc.congr (fun w => (auxiliaryTrace_at S hμ w.1.1.property w.2).symm)

def selectorAperture (L : ℝ≥0) : ℝ := 1/(8*(1+(L:ℝ)))

theorem selectorAperture_range (L : ℝ≥0) : selectorAperture L ∈ Ioc (0:ℝ) (1/4) := by
  refine ⟨by dsimp [selectorAperture]; positivity,(div_le_iff₀ (by positivity)).mpr ?_⟩
  nlinarith [L.coe_nonneg]

theorem auxiliaryTrace_oscillation {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : I)
    {L : ℝ≥0} (hg : LipschitzWith L (S.f t)) {x r d : ℝ} (hr : 0 < r) (hd : |d| ≤ 2*selectorAperture L*r) :
    |auxiliaryTrace S hμ t (x+d)-auxiliaryTrace S hμ t x| ≤ cornerAmplitude S hμ t x r := by
  let Z := apex (S.f t)
  have hD : dist (Z (x+d)) (Z x) ≤ (1+(L:ℝ))*|d| := by
    rw [dist_eq_norm]
    have H := Complex.norm_le_abs_re_add_abs_im (Z (x+d)-Z x)
    change ‖Z (x+d)-Z x‖ ≤ |x+d-x| + |S.f t (x+d)-S.f t x| at H
    have H' := hg.dist_le_mul (x+d) x
    simp only [Real.dist_eq,add_sub_cancel_left] at H H'
    exact H.trans (by linarith)
  have hin : Z (x+d) ∈ closedBall (Z x) (max r 0) := by
    rw [mem_closedBall,max_eq_left hr.le]
    apply hD.trans
    have hn : (1+(L:ℝ))*(2*selectorAperture L) = 1/4 := by dsimp [selectorAperture]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left hd (show 0≤1+(L:ℝ) by positivity),congrArg (·*r) hn]
  rw [auxiliaryTrace_at _ _ t.2,auxiliaryTrace_at _ _ t.2]
  exact (Complex.abs_re_le_norm (hydraulicCoordinate S hμ t (Z (x+d))-hydraulicCoordinate S hμ t (Z x))).trans
    (coordinateAmplitude_bound (sliceCoordinate_continuous S hμ t) hin)

theorem isClosed_selectorBounds {T : Type*} [TopologicalSpace T] {W : T → ℝ → ℝ} {M : T → ℝ → ℝ → ℝ}
    (hW : Continuous (uncurry W)) (hM : ∀ r, Continuous (fun z : T × ℝ => M z.1 z.2 r))
    (θ c a₀ k R : ℝ) (b : Bool) :
    IsClosed {z : T × ℝ | SelectorBounds (W z.1) (M z.1 z.2) z.2 θ c a₀ k R b} := by
  simp only [SelectorBounds,setOf_forall,setOf_and]
  refine isClosed_iInter (fun r => isClosed_iInter (fun _ => IsClosed.inter ?_ (IsClosed.inter ?_ ?_)))
  · refine isClosed_iInter (fun v => isClosed_iInter (fun _ => isClosed_le (continuous_const.mul (hM r)) ?_))
    have hc := selectorPair_continuous hW (deriv_test (testOn_mono flankTest_spec (subset_univ _))) r
    exact continuous_const.mul (hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)))
  · exact isClosed_le continuous_const (hM r)
  · refine isClosed_iInter (fun d => isClosed_iInter (fun _ => isClosed_le ?_ (hM r)))
    exact ((hW.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).sub hW).abs

def selectorGrid (n : ℕ) : ℝ := 1/(n+1:ℝ)

theorem selectorGrid_pos (n : ℕ) : 0 < selectorGrid n := by dsimp [selectorGrid]; positivity

theorem selectorGrid_le_one (n : ℕ) : selectorGrid n ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

def selectorAccuracy (L : ℝ≥0) (n : ℕ) : ℝ :=
  (exists_selector_tolerance (selectorGrid_pos n) (selectorGrid_pos n) (selectorAperture_range L).1).choose

theorem selectorAccuracy_spec (L : ℝ≥0) (n : ℕ) :
    let a := selectorGrid n
    let θ := selectorAperture L
    let ε := selectorAccuracy L n
    0 < ε ∧ 10*ε < a ∧ ε*(3*a*θ^2*selectorNorm vertexTest+6*selectorNorm flankTest*selectorNorm (deriv vertexTest)) <
      a*a*θ^2 :=
  (exists_selector_tolerance (selectorGrid_pos n) (selectorGrid_pos n) (selectorAperture_range L).1).choose_spec

theorem profile_in_flux_class {a b : ℝ} (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper)
    (t : Icc a b) (x : ℝ) (hc : IsCorner (S.f t) x) (H : SelectedTraceProfile S hμ t x)
    {L : ℝ≥0} (hL : LipschitzWith L (S.f t)) :
    ∃ (n m : ℕ) (sign : Bool), (t,x) ∈ candidateSet (fun t : Icc a b => S.f t) L (selectorAccuracy L n) (selectorGrid m) (selectorGrid n) ∧
      SelectorBounds (auxiliaryTrace S hμ t) (cornerAmplitude S hμ t x) x (selectorAperture L)
        (selectorGrid n) (selectorGrid n) (2-selectorGrid n) (selectorGrid m) sign := by
  obtain ⟨p,q,hpq,fit⟩ := approxCorner hL hc
  obtain ⟨hpos,k,hk,hk₁,A,hA,hrat,hprof⟩ := H
  let M := cornerAmplitude S hμ t x
  have hW : Continuous (auxiliaryTrace S hμ t) := by
    have H := (hydraulicState S hμ t).stream_cont.comp (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk hL.continuous))
    exact H.congr (fun z => (auxiliaryTrace_at S hμ t.2 z).symm)
  obtain ⟨b₀,c,hc',hflux⟩ := selector_flux_of_profile hW hk hk₁ hA (by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with r hr; exact hpos r hr) hprof
  let k' := (k+2)/2
  have hkk : k<k' := by dsimp [k']; linarith [hk.2]
  have hk₂ : k'<2 := by dsimp [k']; linarith [hk.2]
  obtain ⟨a₀,h₀,hpow⟩ := power_lower_of_dyadic hpos
    ((coordinateAmplitude_mono (sliceCoordinate_continuous S hμ t) (apex (S.f t) x)).monotoneOn _) hk.1 hkk hrat
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (lt_min (abs_pos.mpr (sub_ne_zero.mpr hpq.symm))
    (lt_min hc' (lt_min h₀ (sub_pos.mpr hk₂))))
  change selectorGrid n < _ at hn
  obtain ⟨hj,hc₁,ha₀,hk'⟩ : selectorGrid n < |q-p| ∧ selectorGrid n < c ∧ selectorGrid n < a₀ ∧ selectorGrid n < 2-k' := by
    simpa only [lt_min_iff] using hn
  obtain ⟨ρ,hρ,hfit⟩ := fit (selectorAccuracy L n) (selectorAccuracy_spec L n).1
  obtain ⟨R,hR,HR⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp (hflux.and hpow)
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (lt_min hρ hR)
  have hm' : selectorGrid m < ρ ∧ selectorGrid m < R := lt_min_iff.mp hm
  refine ⟨n,m,b₀,⟨p,q,hfit.mono le_rfl hm'.1.le,hj.le⟩,?_⟩
  intro r hr
  have hh := HR (show r∈Ioc 0 R from ⟨hr.1,hr.2.trans hm'.2.le⟩)
  have hrr : r ≤ 1 := hr.2.trans (selectorGrid_le_one m)
  refine ⟨fun v hv => (mul_le_mul_of_nonneg_right hc₁.le (hpos r hr.1).le).trans (hh.1 v (hv.trans (selectorAperture_range L).2)),?_,
    fun d hd => auxiliaryTrace_oscillation S hμ t hL hr.1 hd⟩
  apply le_trans _ hh.2
  exact mul_le_mul ha₀.le (Real.rpow_le_rpow_of_exponent_ge hr.1 hrr (by linarith)) (rpow_nonneg hr.1.le _) h₀.le

end Muskat.Two
