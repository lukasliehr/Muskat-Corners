module

public import Muskat.One.ExteriorPhases
public import Muskat.One.ScaledReflection
public import Muskat.One.ScaledChartDomain
public import Muskat.One.ReflectedDifferential
public import Muskat.Analysis.ClippedFlux

@[expose] public section

/-! Scale-uniform localization and classical equations in the exterior parameter rectangle. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ComplexConjugate Laplacian

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- All points of a sufficiently small rescaled physical disk, excluding the central
vertical line, lie above a smooth part of the original graph. -/
theorem rescaled_flanks {mL mR : ℝ} (hs : InitialSides g x₀ mL mR) :
    ∃ Y > 0, ∀ {y : ℝ}, 0 < y → y ≤ Y → ∀ {x : ℝ}, x ≠ 0 → |x| < 1 →
      ContDiffAt ℝ ∞ (rescaleGraph g (C.F 0) (C.rayRadius y)) x := by
  obtain ⟨d,hd,H⟩ := hs.1
  have hc : Continuous C.rayRadius := by unfold rayRadius; fun_prop
  have hh : C.rayRadius 0 < d := by simpa [rayRadius] using hd
  obtain ⟨v,hv,hv'⟩ := Metric.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hh))
  refine ⟨v/2,half_pos hv,?_⟩
  intro y hy hy' x hx hx'
  let r := C.rayRadius y
  have hr : 0 < r := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne (by simp [hy.ne'])))
  have hrd : r < d := hv' (mem_ball_zero_iff.mpr (by rw [Real.norm_eq_abs,abs_of_pos hy]; linarith))
  have hnx : r*x ≠ 0 := mul_ne_zero hr.ne' hx
  have hnx' : |r*x| < d := by rw [abs_mul,abs_of_pos hr]; exact (mul_lt_of_lt_one_right hr hx').trans hrd
  have hpt : (C.F 0).re+r*x ∈ Ioo (x₀-d) x₀ ∪ Ioo x₀ (x₀+d) := by
    rw [C.tip]; change x₀+r*x ∈ _
    have hb := abs_lt.mp hnx'
    rcases lt_or_gt_of_ne hnx with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩
  have h := H.contDiffAt ((isOpen_Ioo.union isOpen_Ioo).mem_nhds hpt)
  exact ((h.comp x (contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id))).sub contDiffAt_const).div_const r

theorem reflectedMap_continuous (hg : Continuous g) : Continuous C.reflectedMap :=
  (graphReflectionHomeomorph hg).continuous.comp (C.F.continuous.comp Complex.continuous_conj)

theorem reflected_collar_data_with_graph {mL mR : ℝ} (hs : InitialSides g x₀ mL mR) {L : ℝ≥0}
    (hg : LipschitzWith L g) (hmap : BijOn C.F {z | z.im < 0} (below g))
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ a₀ > 0, ∃ Y > 0, ∀ {y a e s : ℝ} (hy : 0 < y), y ≤ Y → 0 < a → a ≤ a₀ →
      0 < e → e < 1/64 → s ≤ δ*(1/16)^2/4 →
      let G := rescaleGraph g (C.F 0) (C.rayRadius y)
      ∀ (hG : LipschitzWith L G) (V : DiskObstacle e s (capSource (capCompletion (below G) (2*(1/16)))
        (capCompletion_open (isOpen_below hG.continuous) _).measurableSet)),
      (∀ w, e < ‖w‖ → ‖w‖ < 1/16 → V.value w ≤ δ*‖w‖^2) →
      let Ξ := (C.scaledChart hy).reflectedMap
      (∀ z ∈ upperRect (4*a) 0, ‖Ξ z‖ < 1/64) ∧
      (∀ z ∈ upperRect (4*a) 0, b*|z.re| ≤ z.im → V.value (Ξ z) = 0) ∧
      (∀ z ∈ upperRect (4*a) 0, 0 < z.im → 0 < V.value (Ξ z) →
        ContDiffAt ℝ 2 G ((C.scaledChart hy).F (conj z)).re ∧ ContDiffAt ℝ 2 Ξ z ∧ ContDiffAt ℝ 2 V.value (Ξ z) ∧ (Δ V.value) (Ξ z) = 1) ∧
      (∀ q : ℂ, ‖q‖ < 1/16 → 0 < V.value q → q.im-G q.re < (1/8)*‖q‖) := by
  have hη : 0 < b/2 := half_pos hb
  obtain ⟨k,hk,Y₁,hY₁,hclear⟩ := C.scaled_reflected_clearance hs hg hmap hη (by linarith)
  let κ := min k (1/8)
  have hκ : 0 < κ := lt_min hk (by norm_num)
  obtain ⟨δ,hδ,Hc⟩ := diskObstacle_collar_uniform L hκ
  obtain ⟨Y₂,hY₂,Himg⟩ := C.uniform_chart_images hg.continuous hs
  obtain ⟨Y₃,hY₃,Hfl⟩ := C.rescaled_flanks hs
  let A := (2+2*(L:ℝ))
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨a₁,ha₁,ha₁',Himg'⟩ := Himg (1/(64*A)) (by positivity)
  refine ⟨min δ 1,lt_min hδ zero_lt_one,min_le_right _ _,a₁/2,half_pos ha₁,
    min Y₁ (min Y₂ Y₃),lt_min hY₁ (lt_min hY₂ hY₃),?_⟩
  intro y a e s hy hY ha ha' he he' hsmall G hG V H Ξ
  let D := C.scaledChart hy
  have HF z : D.F z = C.scaledMap y z := C.scaledChart_apply hy z
  have hG0 : G 0 = 0 := by simp [G,rescaleGraph, C.tip,apex]
  have HC := Hc hG (ρ := 1/16) (by norm_num) he.le (by linarith) (by norm_num)
    (hsmall.trans (by nlinarith [min_le_left δ 1])) V (fun w hwe hwρ => (H w hwe hwρ).trans
      (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _)))
  have norm_small {z : ℂ} (hz : z ∈ upperRect (4*a) 0) : ‖z‖ ≤ 4*a₁ := by
    have hx : |z.re| ≤ 4*a := abs_le.mpr ⟨by linarith [hz.1],hz.2.1⟩
    have ht : |z.im| ≤ 4*a := by rw [abs_of_nonneg hz.2.2.1]; exact hz.2.2.2
    linarith [Complex.norm_le_abs_re_add_abs_im z]
  have image_small {z : ℂ} (hz : z ∈ upperRect (4*a) 0) : ‖Ξ z‖ < 1/64 := by
    have hI := Himg' hy (hY.trans (le_trans (min_le_right ..) (min_le_left ..))) (conj z) (neg_nonpos.mpr hz.2.2.1)
      ((Complex.norm_conj z) ▸ norm_small hz)
    have hJ := (graphReflection_lipschitz hG).dist_le_mul (D.F (conj z)) 0
    have hJ0 : graphReflection G 0 = 0 := by apply Complex.ext <;> simp [graphReflection,hG0]
    rw [hJ0,dist_zero_right,dist_zero_right,HF] at hJ
    change ‖graphReflection G (D.F (conj z))‖ < 1/64
    rw [HF]
    push_cast at hJ
    exact hJ.trans_lt (by change A*‖C.scaledMap y (conj z)‖ < 1/64; have := (lt_div_iff₀ (show 0<64*A by positivity)).mp hI; linarith)
  refine ⟨fun _ hz => image_small hz,?_,?_,fun q hq hpos =>
    (HC q hq hpos).trans_le (mul_le_mul_of_nonneg_right (min_le_right ..) (norm_nonneg q))⟩
  · intro z hz hfar
    apply le_antisymm _ (V.bounds _).1
    by_contra! hpos
    have hs0 : z ≠ 0 := by
      rintro rfl
      have hΞ0 : Ξ 0 = 0 := by change graphReflection G (D.F (conj 0))=0; simp [HF,scaledMap,graphReflection,hG0]; rfl
      rw [hΞ0,V.boundary _ (fun h => he.not_gt (by simpa using h.1)),capLift_inner s (by simp)] at hpos
      linarith
    have hsmall' := image_small hz
    have hθ : b/2*‖z‖ ≤ z.im := by
      have h := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonneg hz.2.2.1] at h
      nlinarith [mul_le_mul_of_nonneg_left h hb.le,mul_le_mul_of_nonneg_right hb₁ hz.2.2.1]
    have hK := hclear hy (hY.trans (min_le_left ..)) z (norm_pos_iff.mpr hs0) ((norm_small hz).trans ha₁'.le) hθ
    have hp := HC (Ξ z) (by linarith) hpos
    change k*‖Ξ z‖ ≤ (Ξ z).im-G (Ξ z).re at hK
    exact hp.not_ge ((mul_le_mul_of_nonneg_right (min_le_left ..) (norm_nonneg (Ξ z))).trans hK)
  · intro z hz hzi hv
    let p := Ξ z
    have hpn := image_small hz
    have hpin : e < ‖p‖ := by
      by_contra! h
      have H' := V.boundary p (fun h' => h.not_gt h'.1)
      rw [capLift_inner s (by linarith)] at H'
      exact hv.ne' H'
    have hpp : 0 < ‖p‖ := he.trans hpin
    have hm := C.scaledMap_into_graph hmap hy (show (conj z).im < 0 from neg_lt_zero.mpr hzi)
    change (C.scaledMap y (conj z)).im < G (C.scaledMap y (conj z)).re at hm
    have hpG : G p.re < p.im := by
      change G (D.F (conj z)).re < 2*G (D.F (conj z)).re - (D.F (conj z)).im
      rw [HF]; linarith
    have hpne : p.re ≠ 0 := by
      intro hzero
      have hgap := HC p (by linarith) hv
      rw [hzero,hG0] at hgap hpG
      have heq : p = p.im*Complex.I := by apply Complex.ext <;> simp [hzero]
      have hnorm : ‖p‖ = p.im := by conv_lhs => rw [heq]; rw [norm_mul,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpG,mul_one]
      rw [hnorm] at hgap
      nlinarith [mul_le_mul_of_nonneg_right (min_le_right k (1/8)) hpG.le]
    have hfl := Hfl hy (hY.trans ((min_le_right ..).trans (min_le_right ..))) hpne
      ((Complex.abs_re_le_norm p).trans_lt (by linarith))
    have hcl := V.analytic_positive_exterior hG.continuous (by norm_num) (z := p)
      ⟨hpin,by linarith⟩ (by linarith) hpG hv
    exact ⟨hfl.of_le (show (2:ℕ∞ω) ≤ ∞ by decide),D.reflected_contDiffAt hzi (hfl.of_le (show (2:ℕ∞ω) ≤ ∞ by decide)),hcl.1.contDiffAt,hcl.2⟩

theorem reflected_collar_data {mL mR : ℝ} (hs : InitialSides g x₀ mL mR) {L : ℝ≥0}
    (hg : LipschitzWith L g) (hmap : BijOn C.F {z | z.im < 0} (below g))
    {b : ℝ} (hb : 0 < b) (hb₁ : b ≤ 1) :
    ∃ δ > 0, δ ≤ 1 ∧ ∃ a₀ > 0, ∃ Y > 0, ∀ {y a e s : ℝ} (hy : 0 < y), y ≤ Y → 0 < a → a ≤ a₀ →
      0 < e → e < 1/64 → s ≤ δ*(1/16)^2/4 →
      let G := rescaleGraph g (C.F 0) (C.rayRadius y)
      ∀ (hG : LipschitzWith L G) (V : DiskObstacle e s (capSource (capCompletion (below G) (2*(1/16)))
        (capCompletion_open (isOpen_below hG.continuous) _).measurableSet)),
      (∀ w, e < ‖w‖ → ‖w‖ < 1/16 → V.value w ≤ δ*‖w‖^2) →
      let Ξ := (C.scaledChart hy).reflectedMap
      (∀ z ∈ upperRect (4*a) 0, ‖Ξ z‖ < 1/64) ∧
      (∀ z ∈ upperRect (4*a) 0, b*|z.re| ≤ z.im → V.value (Ξ z) = 0) ∧
      (∀ z ∈ upperRect (4*a) 0, 0 < z.im → 0 < V.value (Ξ z) →
        ContDiffAt ℝ 2 Ξ z ∧ ContDiffAt ℝ 2 V.value (Ξ z) ∧ (Δ V.value) (Ξ z) = 1) ∧
      (∀ q : ℂ, ‖q‖ < 1/16 → 0 < V.value q → q.im-G q.re < (1/8)*‖q‖) := by
  obtain ⟨δ,hδ,hδ',a₀,ha₀,Y,hY,H⟩ := C.reflected_collar_data_with_graph hs hg hmap hb hb₁
  refine ⟨δ,hδ,hδ',a₀,ha₀,Y,hY,?_⟩
  intro y a e s hy hyr ha ha' he he' hsmall G hG V hθ Ξ
  obtain ⟨hi,hz,hr,hf⟩ := H hy hyr ha ha' he he' hsmall hG V hθ
  exact ⟨hi,hz,fun z hU ht hp => (hr z hU ht hp).2,hf⟩

end Muskat.Proof.CornerChart
