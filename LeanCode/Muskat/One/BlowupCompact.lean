module

public import Muskat.Analysis.CompactFields
public import Muskat.One.BlowupData

@[expose] public section

/-! # Actual blow-up compactness, including first derivatives and the source equation -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem loc_reindex {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F] {f : ℕ → E → F} {g : E → F}
    (h : TendstoLocallyUniformly f g atTop) {σ : ℕ → ℕ} (hσ : StrictMono σ) :
    TendstoLocallyUniformly (f ∘ σ) g atTop := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨O,hO,H⟩ := Metric.tendstoLocallyUniformly_iff.mp h ε hε x
  exact ⟨O,hO,hσ.tendsto_atTop H⟩

theorem loc_eval {E F : Type*} [TopologicalSpace E] [PseudoMetricSpace F] {f : ℕ → E → F} {g : E → F}
    (h : TendstoLocallyUniformly f g atTop) (x : E) : Tendsto (fun n => f n x) atTop (𝓝 (g x)) :=
  (tendstoLocallyUniformlyOn_univ.mpr h).tendsto_at (mem_univ x)

theorem graph_value_bound {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {M : ℝ} (hb : |g 0| ≤ M) (x : ℝ) : |g x| ≤ M + L*|x| := by
  have h := abs_sub_le (g x) (g 0) 0
  simp only [sub_zero] at h
  have H := hg.dist_le_mul x 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero] at H
  linarith

theorem obstacle_bound_ball {L : ℝ≥0} (P : GraphObstacle L) {M : ℝ} (hM : |P.current 0| ≤ M)
    {R : ℝ} (hR : 0 ≤ R) {z : ℂ} (hz : ‖z‖ ≤ R) : |P.u z| ≤ 16*(M+((L:ℝ)+1)*R)^2 := by
  have h := graph_value_bound P.current_lipschitz hM z.re
  have hr := z.abs_re_le_norm.trans hz
  have hi := z.abs_im_le_norm.trans hz
  have HM := (abs_nonneg _).trans hM
  have H₁ : max 0 (P.current z.re - z.im) ≤ M+((L:ℝ)+1)*R := by
    apply max_le (by positivity)
    linarith [le_abs_self (P.current z.re), neg_abs_le z.im, mul_le_mul_of_nonneg_left hr L.coe_nonneg]
  rw [abs_of_nonneg (P.nonneg _)]
  apply (P.bounds z).2.trans
  exact mul_le_mul_of_nonneg_left ((sq_le_sq₀ (le_max_left _ _) (by positivity)).mpr H₁) (by norm_num)

theorem obstacle_equicontinuous {L : ℝ≥0} {P : ℕ → GraphObstacle L} {M : ℝ}
    (hM : ∀ n, |(P n).current 0| ≤ M) : Equicontinuous (fun n => (P n).u) := by
  obtain ⟨C,hC,H⟩ := obstacle_gradient_bound
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  let R := ‖x‖+2
  have hr : 0 ≤ R := by dsimp [R]; positivity
  let B := C*(16*(M+((L:ℝ)+1)*R)^2)+1
  have hB : 0 < B := by dsimp [B]; positivity
  let δ := min 1 (ε/B)
  refine ⟨δ, lt_min zero_lt_one (div_pos hε hB), fun y hy n => ?_⟩
  have he (z : ℂ) (hz : z ∈ ball 0 R) : ‖fderiv ℝ (P n).u z‖ ≤ B := by
    have H₁ := H ((isOpen_below (P n).current_lipschitz.continuous).measurableSet.diff
      (isOpen_below (P n).initial_lipschitz.continuous).measurableSet) (P n).smooth (P n).nonneg (P n).poisson z
    have H₂ := obstacle_bound_ball (P n) (hM n) hr (mem_ball_zero_iff.mp hz).le
    rw [abs_of_nonneg ((P n).nonneg z)] at H₂
    dsimp [B]
    nlinarith [mul_le_mul_of_nonneg_left H₂ hC.le, sq_nonneg (‖fderiv ℝ (P n).u z‖-1)]
  have hx : x ∈ ball 0 R := mem_ball_zero_iff.mpr (by dsimp [R]; linarith)
  have hy' : y ∈ ball 0 R := by
    have H := dist_triangle y x 0
    rw [dist_zero_right,dist_zero_right] at H
    exact mem_ball_zero_iff.mpr (by dsimp [R]; linarith [hy.trans_le (min_le_left _ _)])
  have H' := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z _ => (P n).smooth.differentiable (by decide) z) he (convex_ball _ _) hy' hx
  rw [dist_eq_norm] at hy ⊢
  rw [norm_sub_rev x y] at H'
  exact H'.trans_lt (by linarith [(lt_div_iff₀ hB).mp (hy.trans_le (min_le_right _ _))])

/-- The weak source equation passes under locally uniform field and graph limits. -/
theorem weakLap_graph_limit {u : ℕ → ℂ → ℝ} {g h : ℕ → ℝ → ℝ} {v : ℂ → ℝ} {g' h' : ℝ → ℝ}
    (H : ∀ n, WeakLap univ (u n) ((below (g n) \ below (h n)).indicator fun _ => 1))
    (cu : ∀ n, Continuous (u n)) (cg : ∀ n, Continuous (g n)) (ch : ∀ n, Continuous (h n))
    (cg' : Continuous g') (ch' : Continuous h')
    (hg : ∀ x, Tendsto (fun n => g n x) atTop (𝓝 (g' x)))
    (hh : ∀ x, Tendsto (fun n => h n x) atTop (𝓝 (h' x)))
    (hu : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x)))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ M : ℝ, ∀ n z, z ∈ K → |u n z| ≤ M) :
    WeakLap univ v ((below g' \ below h').indicator fun _ => 1) := by
  intro φ hφ
  obtain ⟨cΔ,kΔ⟩ := test_laplacian_regular hφ
  obtain ⟨M,hM⟩ := hb _ kΔ
  let V (n : ℕ) (z : ℂ) := u n z * (Δ φ) z
  have h1 := tendsto_integral_of_dominated_convergence (μ := volume) (F := V) (f := fun z => v z*(Δ φ) z)
    (fun z => M*|(Δ φ) z|) (fun n => ((cu n).mul cΔ).aestronglyMeasurable) ((cΔ.integrable_of_hasCompactSupport kΔ).abs.const_mul _) (fun n => by
      filter_upwards with z
      by_cases hz : z ∈ tsupport (Δ φ)
      · simpa [V,Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_right (hM n z hz) (abs_nonneg ((Δ φ) z))
      · simp [V,image_eq_zero_of_notMem_tsupport hz])
    (ae_of_all _ (fun z => (hu z).mul_const _))
  let A (n : ℕ) := below (g n) \ below (h n)
  let B := below g' \ below h'
  have hnull (k : ℝ → ℝ) (hk : Continuous k) : ∀ᵐ z : ℂ, z.im ≠ k z.re := by
    simpa [ae_iff] using volume_graph_zero hk.measurable
  have hgmem {k : ℕ → ℝ → ℝ} {k' : ℝ → ℝ} (Hk : ∀ x, Tendsto (fun n => k n x) atTop (𝓝 (k' x)))
      {z : ℂ} (hz : z.im ≠ k' z.re) : ∀ᶠ n in atTop, z ∈ below (k n) ↔ z ∈ below k' := by
    rcases lt_or_gt_of_ne hz with h | h
    · filter_upwards [Hk z.re (Ioi_mem_nhds h)] with n hn using iff_of_true hn h
    · filter_upwards [Hk z.re (Iio_mem_nhds h)] with n hn
      change z.im < k n z.re ↔ z.im < k' z.re
      exact iff_of_false (not_lt.mpr (le_of_lt (show k n z.re < z.im from hn))) (not_lt.mpr h.le)
  have h2 := tendsto_integral_of_dominated_convergence (μ := volume) (F := fun n => (A n).indicator φ)
    (f := B.indicator φ) (fun z => |φ z|) (fun n => hφ.1.continuous.aestronglyMeasurable.indicator
      (((isOpen_below (cg n)).measurableSet).diff ((isOpen_below (ch n)).measurableSet))) ((hφ.1.continuous.integrable_of_hasCompactSupport hφ.2.1).abs) (fun n => by
        filter_upwards with z
        by_cases hz : z ∈ A n <;> simp [hz,abs_nonneg])
    (by
      filter_upwards [hnull g' cg', hnull h' ch'] with z hz hz'
      apply tendsto_const_nhds.congr'
      filter_upwards [hgmem hg hz,hgmem hh hz'] with n hn hm
      have he : z ∈ A n ↔ z ∈ B := and_congr hn (not_congr hm)
      by_cases h : z ∈ B <;> simp [h,he])
  have he (Q : Set ℂ) : (fun z => Q.indicator (fun _ => (1:ℝ)) z * φ z) = Q.indicator φ := by
    funext z; by_cases hz : z ∈ Q <;> simp [hz]
  simp only [setIntegral_univ,he]
  apply tendsto_nhds_unique h1
  apply h2.congr'
  filter_upwards with n
  simpa only [V,A,setIntegral_univ,he] using (H n φ hφ).symm

theorem graph_subseq {L : ℝ≥0} {g : ℕ → ℝ → ℝ} (hg : ∀ n, LipschitzWith L (g n))
    {M : ℝ} (hb : ∀ n, |g n 0| ≤ M) :
    ∃ (q : ℝ → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧ TendstoLocallyUniformly (g ∘ σ) q atTop := by
  apply locally_uniform_subsequence _ (fun x => ⟨M+L*|x|,fun n => graph_value_bound (hg n) (hb n) x⟩)
  intro x
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  have hL : 0 < (L:ℝ)+1 := by positivity
  refine ⟨ε/(L+1),div_pos hε hL,fun y hy n => ?_⟩
  apply ((hg n).dist_le_mul x y).trans_lt
  rw [dist_comm x y]
  linarith [(lt_div_iff₀ hL).mp hy,dist_nonneg (x := y) (y := x)]

/-- For any sequence of profiles, bounded graph heights at the origin suffice
for local compactness of the heights, obstacle potentials, and their first
derivatives. The limit has the exact obstacle source and reconstructs its domain. -/
theorem GraphObstacle.compactness {L : ℝ≥0} (P : ℕ → GraphObstacle L) {M : ℝ}
    (hi : ∀ n, |(P n).initial 0| ≤ M) (hc : ∀ n, |(P n).current 0| ≤ M) :
    ∃ (Q : GraphObstacle L) (σ : ℕ → ℕ), StrictMono σ ∧
      TendstoLocallyUniformly (fun n => (P (σ n)).initial) Q.initial atTop ∧
      TendstoLocallyUniformly (fun n => (P (σ n)).current) Q.current atTop ∧
      TendstoLocallyUniformly (fun n => (P (σ n)).u) Q.u atTop ∧
      TendstoLocallyUniformly (fun n => fderiv ℝ (P (σ n)).u) (fderiv ℝ Q.u) atTop := by
  obtain ⟨g,i,hi',hI⟩ := graph_subseq (fun n => (P n).initial_lipschitz) hi
  obtain ⟨h,j,hj',hC⟩ := graph_subseq (fun n => (P (i n)).current_lipschitz) (fun n => hc (i n))
  obtain ⟨v,k,hk',hV⟩ := locally_uniform_subsequence ((obstacle_equicontinuous hc).comp (i ∘ j))
    (fun z => ⟨16*(M+((L:ℝ)+1)*‖z‖)^2,fun n => (obstacle_bound_ball (P (i (j n))) (hc _) (norm_nonneg _) le_rfl)⟩)
  let σ := i ∘ j ∘ k
  let N := P ∘ σ
  have h0' : TendstoLocallyUniformly (fun n => (N n).initial) g atTop := loc_reindex hI (hj'.comp hk')
  have h1' : TendstoLocallyUniformly (fun n => (N n).current) h atTop := loc_reindex hC hk'
  have h2' : TendstoLocallyUniformly (fun n => (N n).u) v atTop := hV
  have tg := loc_eval h0'
  have th := loc_eval h1'
  have tv := loc_eval h2'
  have hg : LipschitzWith L g := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((tg x).dist (tg y)) (Eventually.of_forall (fun n => (N n).initial_lipschitz.dist_le_mul x y))
  have hh : LipschitzWith L h := LipschitzWith.of_dist_le_mul fun x y =>
    le_of_tendsto ((th x).dist (th y)) (Eventually.of_forall (fun n => (N n).current_lipschitz.dist_le_mul x y))
  have hm n := ((isOpen_below (N n).current_lipschitz.continuous).measurableSet.diff
    (isOpen_below (N n).initial_lipschitz.continuous).measurableSet)
  obtain ⟨cV,hDV⟩ := gradients_of_local_uniform hm (fun n => (N n).smooth) (fun n => (N n).poisson) h2'
  have hw := weakLap_graph_limit (fun n => (N n).poisson) (fun n => (N n).smooth.continuous)
    (fun n => (N n).current_lipschitz.continuous) (fun n => (N n).initial_lipschitz.continuous) hh.continuous hg.continuous th tg tv (fun K hK => by
      obtain ⟨R,hR⟩ := hK.isBounded.subset_closedBall (0:ℂ)
      exact ⟨16*(M+((L:ℝ)+1)*|R|)^2, fun n z hz => obstacle_bound_ball (N n) (hc _) (abs_nonneg R)
        ((mem_closedBall_zero_iff.mp (hR hz)).trans (le_abs_self R))⟩)
  let Q : GraphObstacle L := {
    initial := g, current := h, u := v, initial_lipschitz := hg, current_lipschitz := hh,
    nested := fun x => le_of_tendsto_of_tendsto' (tg x) (th x) (fun n => (N n).nested x),
    smooth := cV, nonneg := fun z => ge_of_tendsto (tv z) (Eventually.of_forall fun n => (N n).nonneg z),
    poisson := hw, cone := fun z e he => le_of_tendsto_of_tendsto' (tv _) (tv _) (fun n => (N n).cone z e he),
    bounds := fun z => by
      have hzero : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0) := tendsto_const_nhds
      have hy : Tendsto (fun _ : ℕ => z.im) atTop (𝓝 z.im) := tendsto_const_nhds
      have hl := (((hzero.max ((th z.re).sub ((tg z.re).max hy))).pow 2).div_const (16*(1+(L:ℝ)^2)))
      have hr := ((hzero.max ((th z.re).sub hy)).pow 2).const_mul (16:ℝ)
      exact ⟨le_of_tendsto_of_tendsto' hl (tv z) (fun n => ((N n).bounds z).1),
        le_of_tendsto_of_tendsto' (tv z) hr (fun n => ((N n).bounds z).2)⟩ }
  exact ⟨Q,σ,hi'.comp (hj'.comp hk'),h0',h1',h2',hDV⟩

end Muskat.Proof
