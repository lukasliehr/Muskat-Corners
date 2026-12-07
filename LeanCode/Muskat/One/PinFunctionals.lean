module

public import Muskat.One.TraceCutoffs
public import Muskat.One.ObstacleComparison

@[expose] public section

/-! # The pin height and trace moment along the actual loading path -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

/-- The normalized height on the pinned physical annulus, including the zero
value in the defining set so that it is always nonempty. -/
def pinHeight (e ρ : ℝ) (u : ℂ → ℝ) : ℝ :=
  sSup (insert 0 ((fun z : ℂ => u z/‖z‖^2) '' {z : ℂ | e < ‖z‖ ∧ ‖z‖ < ρ}))

/-- The fixed cutoff of the actual contact trace in boundary coordinates. -/
def pinTrace (a : ℝ) (ha : 0 < a) (G : ℝ → ℂ) (V : ℂ → ℝ) (x : ℝ) := traceCutoff a ha x * V (G x)

theorem height_bounded {e ρ s : ℝ} (he : 0 < e) {u : ℂ → ℝ} (hu : ∀ z, u z ∈ Icc 0 s) :
    BddAbove (insert 0 ((fun z : ℂ => u z/‖z‖^2) '' {z : ℂ | e < ‖z‖ ∧ ‖z‖ < ρ})) := by
  have hs := (hu 0).1.trans (hu 0).2
  refine ⟨s/e^2,?_⟩
  rintro h (rfl | ⟨z,hz,rfl⟩)
  · positivity
  · exact div_le_div₀ hs (hu z).2 (sq_pos_of_pos he) ((sq_le_sq₀ he.le (norm_nonneg _)).mpr hz.1.le)

theorem pinHeight_nonneg {e ρ s : ℝ} (he : 0 < e) {u : ℂ → ℝ} (hu : ∀ z, u z ∈ Icc 0 s) : 0 ≤ pinHeight e ρ u :=
  le_csSup (height_bounded he hu) (mem_insert _ _)

theorem value_le_pinHeight {e ρ s : ℝ} (he : 0 < e) {u : ℂ → ℝ} (hu : ∀ z, u z ∈ Icc 0 s)
    {z : ℂ} (hz : e < ‖z‖) (hρ : ‖z‖ < ρ) : u z ≤ pinHeight e ρ u * ‖z‖^2 :=
  (div_le_iff₀ (sq_pos_of_pos (he.trans hz))).mp (le_csSup (height_bounded he hu) (Or.inr ⟨z,⟨hz,hρ⟩,rfl⟩))

theorem pinHeight_le_of_bound {e ρ k : ℝ} (he : 0 < e) (hk : 0 ≤ k) {u : ℂ → ℝ}
    (H : ∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → u z ≤ k*‖z‖^2) : pinHeight e ρ u ≤ k := by
  apply csSup_le (insert_nonempty ..)
  rintro h (rfl | ⟨z,hz,rfl⟩)
  · exact hk
  · exact (div_le_iff₀ (sq_pos_of_pos (he.trans hz.1))).mpr (H _ hz.1 hz.2)

/-- At fixed pin, the height is Lipschitz in the loading parameter. -/
theorem pinHeight_load_change {e ρ s t : ℝ} (he : 0 < e) (hs : 0 ≤ s) (ht : 0 ≤ t) {b : RealField}
    (V : DiskObstacle e s b) (W : DiskObstacle e t b) :
    |pinHeight e ρ V.value-pinHeight e ρ W.value| ≤ |s-t|/e^2 := by
  have bound {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (v : DiskObstacle e s b) (w : DiskObstacle e t b) :
      pinHeight e ρ v.value ≤ pinHeight e ρ w.value + |s-t|/e^2 := by
    apply pinHeight_le_of_bound he (add_nonneg (pinHeight_nonneg he w.bounds) (by positivity))
    intro z hz hρ
    have H := (abs_le.mp (v.load_change hs ht w z)).2
    have hb := value_le_pinHeight he w.bounds hz hρ
    have hn : |s-t| ≤ |s-t|/e^2 * ‖z‖^2 := by
      have heq : |s-t|/e^2 * e^2 = |s-t| := div_mul_cancel₀ _ (pow_ne_zero _ he.ne')
      exact heq.symm.trans_le (mul_le_mul_of_nonneg_left ((sq_le_sq₀ he.le (norm_nonneg _)).mpr hz.le) (by positivity))
    linarith
  have H := bound ht hs W V
  rw [abs_sub_comm t s] at H
  exact abs_le.mpr ⟨by linarith,by linarith [bound hs ht V W]⟩

theorem pinTrace_integrable {e s a : ℝ} (he : 0 < e) (he' : e ≤ 1/2) (ha : 0 < a) {b : RealField}
    (V : DiskObstacle e s b) {G : ℝ → ℂ} (cG : Continuous G) (hG : G 0 = 0) :
    Integrable (fun x => pinTrace a ha G V.value x/x^2) := by
  let f := pinTrace a ha G V.value
  have cf : Continuous f := (traceCutoff a ha).continuous.mul (V.continuous.comp cG)
  have hf : HasCompactSupport f := (traceCutoff a ha).hasCompactSupport.mul_right
  have hg : ∀ᶠ x in 𝓝 (0:ℝ), ‖G x‖ < e := by simpa [hG] using (cG.norm.continuousAt (x := 0)).eventually_lt_const (show ‖G 0‖ < e by simpa [hG] using he)
  have hz : f =ᶠ[𝓝 0] (fun _ => 0) := by
    filter_upwards [hg] with x hx
    have heq := V.boundary (G x) (fun h => hx.not_ge (show e ≤ ‖G x‖ from (pinDomain_bounds (subset_closure h)).1))
    simp [f,pinTrace,heq,capLift_inner s (hx.le.trans he')]
  have cdiv : Continuous (fun x : ℝ => f x/x^2) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases h : x=0
    · subst x
      apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hz] with y hy
      simp [show f y = 0 from hy]
    · exact cf.continuousAt.div (continuousAt_id.pow 2) (pow_ne_zero _ h)
  exact cdiv.integrable_of_hasCompactSupport (by simpa only [div_eq_mul_inv,Pi.mul_def] using (hf.mul_right (f' := fun x : ℝ => (x^2)⁻¹)))

/-- Both quantities used by the simultaneous first-exit argument are continuous
on the physical load interval for any selection of the actual disk solutions. -/
theorem pin_functionals_continuous {e ρ a T : ℝ} (he : 0 < e) (he' : e ≤ 1/2) (ha : 0 < a) (hT : 0 ≤ T)
    {b : RealField} {G : ℝ → ℂ} (cG : Continuous G) (hG : G 0 = 0) {u : ℝ → ℂ → ℝ}
    (H : ∀ s ∈ Icc 0 T, ∃ V : DiskObstacle e s b, u s = V.value) :
    ContinuousOn (fun s => traceMoment (pinTrace a ha G (u s))) (Icc 0 T) ∧
      ContinuousOn (fun s => pinHeight e ρ (u s)) (Icc 0 T) ∧
      traceMoment (pinTrace a ha G (u 0)) = 0 ∧ pinHeight e ρ (u 0) = 0 := by
  let I := Icc (0:ℝ) T
  have hb (s : ℝ) (hs : s ∈ I) (x : ℝ) : pinTrace a ha G (u s) x ∈ Icc 0 T := by
    obtain ⟨V,hV⟩ := H s hs
    rw [hV]
    exact ⟨mul_nonneg ((traceCutoff a ha).nonneg (x := x)) (V.bounds _).1,
      (mul_le_of_le_one_left (V.bounds _).1 ((traceCutoff a ha).le_one (x := x))).trans ((V.bounds _).2.trans hs.2)⟩
  have hpre : G ⁻¹' ball 0 e ∈ 𝓝 (0:ℝ) := cG.continuousAt (x:=0) (by rw [hG]; exact ball_mem_nhds _ he)
  obtain ⟨δ,hδ,hd⟩ := Metric.nhds_basis_ball.mem_iff.mp hpre
  let f (s x : ℝ) := pinTrace a ha G (u s) x/x^2
  have hz (s : ℝ) (hs : s ∈ I) {x : ℝ} (hx : |x| < δ) : f s x = 0 := by
    obtain ⟨V,hV⟩ := H s hs
    have h₀ : ‖G x‖ < e := mem_ball_zero_iff.mp (hd (mem_ball_zero_iff.mpr hx))
    have heq := V.boundary (G x) (fun h => h₀.not_ge (show e ≤ ‖G x‖ from (pinDomain_bounds (subset_closure h)).1))
    simp [f,pinTrace,hV,heq,capLift_inner s (h₀.le.trans he')]
  let K := Icc (-3*a) (3*a)
  have hK : IsCompact K := isCompact_Icc
  letI : IsFiniteMeasure (volume.restrict K) := ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact hK.measure_lt_top⟩
  have eq (s : ℝ) : (∫ x in K, f s x) = traceMoment (pinTrace a ha G (u s)) := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hx' : 3*a ≤ |x| := by
      by_contra! h
      exact hx ⟨by linarith [(abs_lt.mp h).1],(abs_lt.mp h).2.le⟩
    simp [f,pinTrace,traceCutoff_zero ha hx']
  have cl (s : ℝ) (hs : s ∈ I) (z : ℂ) : Tendsto (fun t => u t z) (𝓝[I] s) (𝓝 (u s z)) := by
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨V,hV⟩ := H s hs
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s hη)] with t ht ht'
    obtain ⟨W,hW⟩ := H t ht
    exact (by simpa [hV,hW,Real.dist_eq] using W.load_change ht.1 hs.1 V z : dist (u t z) (u s z) ≤ dist t s).trans_lt (mem_ball.mp ht')
  have cJ : ContinuousOn (fun s => traceMoment (pinTrace a ha G (u s))) I := by
    intro s hs
    simp_rw [← eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => T/δ^2) ?_ ?_ (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      obtain ⟨V,hV⟩ := H t ht
      change AEStronglyMeasurable (fun x => pinTrace a ha G (u t) x / x^2) (volume.restrict K)
      rw [hV]; exact (pinTrace_integrable he he' ha V cG hG).integrableOn.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      filter_upwards with x
      by_cases h : |x| < δ
      · rw [hz t ht h, norm_zero]; positivity
      · change |pinTrace a ha G (u t) x/x^2| ≤ _
        rw [abs_div,abs_of_nonneg (hb t ht x).1,abs_of_nonneg (sq_nonneg _)]
        exact div_le_div₀ hT (hb t ht x).2 (sq_pos_of_pos hδ) (by simpa using (sq_le_sq₀ hδ.le (abs_nonneg x)).mpr (le_of_not_gt h))
    · filter_upwards with x using ((cl s hs (G x)).const_mul (traceCutoff a ha x)).div_const (x^2)
  have cΘ : ContinuousOn (fun s => pinHeight e ρ (u s)) I := by
    intro s hs
    obtain ⟨V,hV⟩ := H s hs
    apply Metric.tendsto_nhds.mpr
    intro η hη
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds s (mul_pos hη (sq_pos_of_pos he)))] with t ht ht'
    obtain ⟨W,hW⟩ := H t ht
    rw [Real.dist_eq,hV,hW]
    exact (pinHeight_load_change he ht.1 hs.1 W V).trans_lt ((div_lt_iff₀ (sq_pos_of_pos he)).mpr (mem_ball.mp ht'))
  obtain ⟨V,hV⟩ := H 0 ⟨le_rfl,hT⟩
  have h₀ : u 0 = 0 := hV.trans (funext fun z => le_antisymm (V.bounds z).2 (V.bounds z).1)
  refine ⟨cJ,cΘ,?_,?_⟩
  · simp [h₀,pinTrace,traceMoment]
  · exact le_antisymm (pinHeight_le_of_bound he le_rfl (fun z _ _ => by simp [h₀])) (hV ▸ pinHeight_nonneg he V.bounds)

end Muskat.Proof
