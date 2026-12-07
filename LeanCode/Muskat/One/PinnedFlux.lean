module

public import Muskat.One.TraceRegularity
public import Muskat.One.ScaledChartDomain
public import Muskat.One.FluxMatching

@[expose] public section

/-! # The uniform upper bound for the actual exterior flux -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def cutoffTrace {a : ℝ} (ha : 0 < a) (y : ℝ) (V : ℂ → ℝ) (u : ℝ) :=
  traceCutoff a ha u*V (C.scaledMap y (u:ℂ))

def exteriorFlux {a : ℝ} (ha : 0 < a) (y : ℝ) (V : ℂ → ℝ) :=
  ∫ u : ℝ, C.inwardFlux y V u * (traceCutoff a ha u*(C.cutoffTrace ha y V u/u^2))

/-- The constants depend only on the fixed diameter cutoff. Local Lipschitz
bounds for the individual trace need only hold at the chosen pin. -/
theorem pinned_flux_upper {a : ℝ} (ha : 0 < a) {L : ℝ≥0} (hg : LipschitzWith L g)
    (hbij : BijOn C.F {z : ℂ | z.im < 0} (below g)) :
    ∃ B ≥ 0, ∃ D ≥ 0, ∀ {y e s : ℝ}, 0 < y → 0 < e → e ≤ 1/2 → 0 ≤ s →
      ∀ {U : Set ℂ} (hU : IsOpen U), below (rescaleGraph g (C.F 0) (C.rayRadius y)) ⊆ U →
      ∀ v : DiskObstacle e s (capSource U hU.measurableSet),
      (∀ z ∈ lowerCap a, ‖C.scaledMap y z‖ < 5/2) →
      (∃ K : ℝ≥0, LipschitzOnWith K (v.value ∘ C.scaledMap y) (lowerCap a)) →
      let J := traceMoment (C.cutoffTrace ha y v.value)
      C.exteriorFlux ha y v.value ≤ B*s*J + D*s^2 + J^2/(2*π) := by
  obtain ⟨B,hB,D,hD,comm⟩ := fixed_cutoff_flux_bound ha
  let d := a/4
  have hd : 0 < d := by dsimp [d]; positivity
  refine ⟨2/d+B,by positivity,D,hD,?_⟩
  intro y e s hy he he' hs U hU hinc v him hlip J
  obtain ⟨K,hK⟩ := hlip
  let G := C.scaledMap y
  let w := v.value ∘ G
  let χ : ℝ → ℝ := traceCutoff a ha
  let χ₀ : ℝ → ℝ := outerTraceCutoff a ha
  let f (u : ℝ) := χ₀ u*w u
  let t (u : ℝ) := (χ*f) u/u^2
  let q := χ*t
  have cf : Continuous w := v.continuous.comp (C.scaledMap_continuous y)
  have fB (u : ℝ) : f u ∈ Icc 0 s :=
    ⟨mul_nonneg (outerTraceCutoff a ha).nonneg (v.bounds _).1,
      (mul_le_of_le_one_left (v.bounds _).1 (outerTraceCutoff a ha).le_one).trans (v.bounds _).2⟩
  obtain ⟨Lf,hf⟩ := cutoff_trace_lipschitz ha hK (fun z => v.bounds _)
  have hf' : LipschitzWith Lf f := hf
  have fK : Function.support f ⊆ closedBall 0 (4*a) := by
    intro u hu
    apply mem_closedBall_zero_iff.mpr
    by_contra! h
    exact hu (by dsimp [f,χ₀]; rw [outerTraceCutoff_zero ha (le_of_lt (show 4*a < |u| from h)),zero_mul])
  have fc : HasCompactSupport f := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal fK isClosed_closedBall)
  have h₀ : 0 ∉ tsupport f := by
    have c0 : Continuous (fun u : ℝ => G (u:ℂ)) := (C.scaledMap_continuous _).comp Complex.continuous_ofReal
    have G0 : G (0:ℂ) = 0 := by simp [G,scaledMap]
    have nh : ∀ᶠ u : ℝ in 𝓝 0, G (u:ℂ) ∈ ball 0 e := c0.continuousAt.preimage_mem_nhds
      (by simpa only [Complex.ofReal_zero,G0] using ball_mem_nhds (0:ℂ) he)
    apply notMem_tsupport_iff_eventuallyEq.mpr
    filter_upwards [nh] with u hu
    have h := mem_ball_zero_iff.mp hu
    change χ₀ u*v.value (G (u:ℂ)) = 0
    rw [v.boundary _ (fun h' => h.not_ge h'.1.le),capLift_inner s (h.le.trans he'),mul_zero]
  have equal (u : ℝ) : (χ*f) u = C.cutoffTrace ha y v.value u := by
    change χ u*(χ₀ u*w u) = χ u*w u
    by_cases h : |u| ≤ 7*a/2
    · rw [show χ₀ u=1 from outerTraceCutoff_one ha h,one_mul]
    · rw [show χ u=0 from traceCutoff_zero ha (by linarith [lt_of_not_ge h])]; ring
  obtain ⟨Lχ,hχ⟩ := ContDiff.lipschitzWith_of_hasCompactSupport (traceCutoff a ha).hasCompactSupport
    ((traceCutoff a ha).contDiff (n := 1)) (by decide)
  obtain ⟨Lg,hg'⟩ := lipschitz_mul_of_compact hχ hf' (traceCutoff a ha).hasCompactSupport fc
  have gc : HasCompactSupport (χ*f) := fc.mul_left
  have g₀ : 0 ∉ tsupport (χ*f) := fun hz => h₀ (tsupport_mul_subset_right (f := χ) (g := f) hz)
  let t₁ (u : ℝ) := (χ*f) u/u
  have htc : HasCompactSupport t₁ := gc.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset _)
  obtain ⟨Lt,h₁⟩ := lipschitz_div_id hg' gc g₀
  obtain ⟨Lt',h₂⟩ := lipschitz_div_id h₁ htc (fun hz => g₀ (tsupport_div_id_subset _ hz))
  have heq : (fun u => t₁ u/u) = t := by funext u; dsimp [t₁,t]; ring
  rw [heq] at h₂
  have tc : HasCompactSupport t := heq ▸ htc.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset t₁)
  obtain ⟨Lq,hq⟩ := lipschitz_mul_of_compact hχ h₂ (traceCutoff a ha).hasCompactSupport tc
  have qc : HasCompactSupport q := tc.mul_left
  have htn (u : ℝ) : 0 ≤ t u := div_nonneg (mul_nonneg (traceCutoff a ha).nonneg (fB u).1) (sq_nonneg _)
  have hqn (u : ℝ) : 0 ≤ q u := mul_nonneg (traceCutoff a ha).nonneg (htn _)
  have qsupport (u : ℝ) (hu : u ∈ Function.support q) : |u| < 3*a := by
    by_contra! h
    exact hu (by change χ u*t u = 0; rw [show χ u = 0 from traceCutoff_zero ha h,zero_mul])
  have hok (u : ℝ) (hu : |u| < 3*a) : f u = w u := by
    change χ₀ u*w u = w u
    rw [show χ₀ u=1 from outerTraceCutoff_one ha (by linarith),one_mul]
  have hdist (u : ℝ) (t : ℝ) (ht : 0 < t) : dist (⟨u,-t⟩:ℂ) (u:ℂ) = t := by
    rw [dist_eq_norm, show (⟨u,-t⟩:ℂ)-(u:ℂ) = -(t:ℂ)*Complex.I by apply Complex.ext <;> simp]
    simp [abs_of_pos ht]
  have hcap (u : ℝ) (hu : |u| < 3*a) (z : ℂ) (hz : z.im ≤ 0) (hb : dist z (u:ℂ) ≤ d) :
      z ∈ lowerCap a := by
    refine ⟨mem_closedBall_zero_iff.mpr ?_,hz⟩
    have H := dist_triangle z (u:ℂ) 0
    simp only [dist_zero_right,Complex.norm_real,Real.norm_eq_abs] at H
    dsimp [d] at hb; linarith
  have hySmall : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h < d := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hd)]
      with h h₁ h₂ using ⟨h₁,h₂⟩
  have upper : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u ∈ Function.support q, w ⟨u,-h⟩ ≤ halfPoisson f ⟨u,-h⟩+(2/d*s)*h := by
    filter_upwards [hySmall] with h hh
    intro u hu
    have hu' := qsupport u hu
    have H := halfDisk_poisson_upper (x := u) hd hs cf hf'.continuous fB (fun _ => (v.bounds _).2) (by
      intro x hx
      have hh' : |x-u| ≤ d := by simpa [← Complex.ofReal_sub] using hx
      have H' := abs_add_le (x-u) u
      rw [sub_add_cancel] at H'
      have hs' : |x| ≤ 7*a/2 := by dsimp [d] at hh'; linarith
      change w x = χ₀ x*w x
      rw [show χ₀ x = 1 from outerTraceCutoff_one ha hs',one_mul]) (by
      intro z hz hzi hp
      exact C.scaled_obstacle_positive_harmonic hbij hy he' hU hinc v hzi
        (him z (hcap u hu' z hzi.le (mem_ball_iff_norm.mpr hz |>.le))) hp) hh.1 hh.2
    convert H using 1 <;> ring
  have slope : ∃ M ≥ 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u ∈ Function.support q, |(w ⟨u,-h⟩-f u)/h| ≤ M := by
    refine ⟨K,K.coe_nonneg,hySmall.mono ?_⟩
    intro h hh u hu
    have hu' := qsupport u hu
    have hχ := hok u hu'
    have h₁ := hcap u hu' (⟨u,-h⟩:ℂ) (neg_nonpos.mpr hh.1.le) ((hdist u h hh.1).trans_le hh.2.le)
    have h₂ := hcap u hu' (u:ℂ) (by simp) (by rw [dist_self]; exact hd.le)
    have H := hK.dist_le_mul _ h₁ _ h₂
    rw [hdist _ _ hh.1,Real.dist_eq] at H
    rw [hχ,abs_div,abs_of_pos hh.1,div_le_iff₀ hh.1]
    exact H
  have lim : ∀ᵐ u : ℝ, u ∈ Function.support q → Tendsto (fun h : ℝ => (w ⟨u,-h⟩-f u)/h)
      (𝓝[>] 0) (𝓝 (C.inwardFlux y v.value u)) := by
    filter_upwards [C.obstacle_normal_limit hg hy he' v] with u hu
    intro hq
    have hu' := qsupport u hq
    rw [hok u hu']
    apply hu (him _ (hcap u hu' (u:ℂ) (by simp) (by rw [dist_self]; exact hd.le)))
    apply lt_of_le_of_ne (v.bounds _).1
    intro hzero
    apply hq
    change χ u*((χ u*f u)/u^2) = 0
    rw [hok u hu', show w u = 0 from hzero.symm]; ring
  have H := weak_normal_matching cf hf' fc hq qc hqn upper slope lim
  have hqi : (∫ u, q u) ≤ traceMoment (χ*f) := integral_mono
    (hq.continuous.integrable_of_hasCompactSupport qc) (h₂.continuous.integrable_of_hasCompactSupport tc)
    (fun u => mul_le_of_le_one_left (htn _) (traceCutoff a ha).le_one)
  have E := comm hs hf' fK h₀ fB (H.trans (mul_le_mul_of_nonneg_left hqi (by positivity)))
  have htJ : traceMoment (χ*f) = J := by unfold traceMoment; simp_rw [equal]; rfl
  rw [htJ] at E
  have heE : (∫ u, C.inwardFlux y v.value u*q u) = C.exteriorFlux ha y v.value := by
    unfold exteriorFlux
    apply integral_congr_ae; filter_upwards with u
    change _*(χ u*((χ*f) u/u^2)) = _
    rw [equal]
  rw [heE] at E
  exact E

end Muskat.Proof.CornerChart
