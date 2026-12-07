module

public import Muskat.One.ChartCollar
public import Muskat.One.PinLipschitz
public import Muskat.One.TraceCutoffs

@[expose] public section

/-! # Compact Lipschitz traces for a fixed pressure-coordinate half-disk -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Proof

def lowerCap (a : ℝ) : Set ℂ := closedBall 0 (4*a) ∩ {z | z.im ≤ 0}

theorem lowerCap_compact (a : ℝ) : IsCompact (lowerCap a) :=
  (isCompact_closedBall _ _).inter_right (isClosed_le Complex.continuous_im continuous_const)

theorem CornerChart.pinned_trace_lipschitz {g : ℝ → ℝ} {x₀ mL mR : ℝ} (C : CornerChart g x₀)
    (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {y a e ρ s k : ℝ}, 0 < y → y*(4*a) ≤ r → 0 < e → 0 < ρ → ρ ≤ 1/2 → e < ρ/4 →
      0 < k → k ≤ 1 → (∀ z ∈ lowerCap a, ‖C.scaledMap y z‖ < ρ/4) →
      ∀ {b : RealField} (v : DiskObstacle e s b), (∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1) →
      (∀ z : ℂ, e < ‖z‖ → ‖z‖ < ρ → v.value z ≤ k^2*‖z‖^2) →
      ∃ K : ℝ≥0, LipschitzOnWith K (v.value ∘ C.scaledMap y) (lowerCap a) := by
  obtain ⟨r,hr,flank⟩ := C.scaledMap_lipschitz_flanks hg hs
  refine ⟨r,hr,?_⟩
  intro y a e ρ s k hy hyr he hρ hr' heρ hk hk' him b V hb H
  let G := C.scaledMap y
  have cg : Continuous G := C.scaledMap_continuous y
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact (lowerCap_compact a)
  intro z hz
  by_cases hp : G z = 0
  · let U := G ⁻¹' ball 0 e
    have hu : U ∈ 𝓝 z := cg.continuousAt.preimage_mem_nhds (hp ▸ ball_mem_nhds (0:ℂ) he)
    refine ⟨0,U,mem_nhdsWithin_of_mem_nhds hu,LipschitzOnWith.of_dist_le_mul ?_⟩
    have hzero (x : ℂ) (hx : x ∈ U) : V.value (G x) = 0 := by
      have hh := mem_ball_zero_iff.mp (show G x ∈ ball 0 e from hx)
      rw [V.boundary _ (fun h => hh.not_ge h.1.le),capLift_inner s (by linarith)]
    intro x hx z hz
    change dist (V.value (G x)) (V.value (G z)) ≤ _
    rw [hzero x hx,hzero z hz,dist_self]; positivity
  have hGp := norm_pos_iff.mpr hp
  have hloc : ∃ K : ℝ≥0, ∃ U ∈ 𝓝[lowerCap a] z, LipschitzOnWith K G U := by
    rcases (show z.im ≤ 0 from hz.2).lt_or_eq with hneg | hreal
    · obtain ⟨K,U,hU,HK⟩ := ((C.scaledMap_analytic hy _ hneg).restrictScalars (𝕜 := ℝ)).contDiffAt
        (n := 1) |>.exists_lipschitzOnWith
      exact ⟨K,U,mem_nhdsWithin_of_mem_nhds hU,HK⟩
    · have hze : z = (z.re:ℂ) := by apply Complex.ext <;> simp [hreal]
      have hzr : z.re ≠ 0 := by
        intro h
        have h₀ : z=0 := by rw [hze,h]; simp
        exact hp (by simp [G,CornerChart.scaledMap,h₀])
      have hzn : |z.re| ≤ 4*a := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.mp hz.1)
      obtain ⟨δ,hδ,K,hlip⟩ := flank hy (abs_pos.mpr hzr) ((mul_le_mul_of_nonneg_left hzn hy.le).trans hyr)
      refine ⟨K,ball (z.re:ℂ) δ ∩ {w : ℂ | w.im ≤ 0},?_,hlip⟩
      apply inter_mem (mem_nhdsWithin_of_mem_nhds (hze ▸ ball_mem_nhds _ hδ))
      exact mem_of_superset self_mem_nhdsWithin inter_subset_right
  obtain ⟨K,U,hU,hlip⟩ := hloc
  let b₀ := ball (G z) (‖G z‖/2)
  have he' : G ⁻¹' b₀ ∈ 𝓝 z := cg.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (half_pos hGp))
  let C₀ := 1280*k*‖G z‖
  have hc : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hV : LipschitzOnWith ⟨C₀,hc⟩ V.value b₀ :=
    LipschitzOnWith.of_dist_le_mul (pin_local_lipschitz he hρ hr' heρ hk hk' V hb H hGp (him z hz))
  exact ⟨⟨C₀,hc⟩*K,U ∩ (G ⁻¹' b₀),inter_mem hU (mem_nhdsWithin_of_mem_nhds he'),
    hV.comp (hlip.mono inter_subset_left) inter_subset_right⟩

/-- Cut off a Lipschitz diameter trace. The zero boundary of the cutoff
allows arbitrary values of w outside the cap. -/
theorem cutoff_trace_lipschitz {a s : ℝ} (ha : 0 < a) {w : ℂ → ℝ} {K : ℝ≥0}
    (hw : LipschitzOnWith K w (lowerCap a)) (hb : ∀ z, w z ∈ Icc 0 s) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x : ℝ => outerTraceCutoff a ha x*w x) := by
  let χ := outerTraceCutoff a ha
  obtain ⟨C,hC⟩ := ContDiff.lipschitzWith_of_hasCompactSupport χ.hasCompactSupport (χ.contDiff (n := 1)) (by decide)
  have hs : 0 ≤ s := (hb 0).1.trans (hb 0).2
  let L : ℝ := K+(C:ℝ)*s
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hc (x y : ℝ) : |χ x-χ y| ≤ (C:ℝ)*|x-y| := hC.dist_le_mul x y
  have hχ (x : ℝ) : |χ x| ≤ 1 := by rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
  have hbound (x : ℝ) : |w x| ≤ s := by rw [abs_of_nonneg (hb x).1]; exact (hb x).2
  have hfar (x y : ℝ) (hy : 4*a ≤ |y|) : |χ x*w x - χ y*w y| ≤ L*|x-y| := by
    have he := outerTraceCutoff_zero ha hy
    change χ y = 0 at he
    have H := hc x y
    rw [he,sub_zero] at H
    rw [he,zero_mul,sub_zero,abs_mul]
    have HH := mul_le_mul H (hbound x) (abs_nonneg _) (mul_nonneg C.coe_nonneg (abs_nonneg _))
    dsimp [L]; nlinarith only [HH,mul_nonneg K.coe_nonneg (abs_nonneg (x-y))]
  refine ⟨⟨L,hL⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change |χ x*w x-χ y*w y| ≤ L*|x-y|
  by_cases hy : 4*a ≤ |y|
  · exact hfar _ _ hy
  by_cases hx : 4*a ≤ |x|
  · simpa only [abs_sub_comm (χ y*w y) (χ x*w x),abs_sub_comm y x] using hfar y x hx
  have inc (u : ℝ) (hu : |u| ≤ 4*a) : (u:ℂ) ∈ lowerCap a :=
    ⟨mem_closedBall_zero_iff.mpr (by simpa using hu),by simp⟩
  have h := hw.dist_le_mul x (inc x (le_of_not_ge hx)) y (inc y (le_of_not_ge hy))
  rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,Real.dist_eq] at h
  have hh := abs_sub_le (χ x*w x) (χ x*w y) (χ y*w y)
  rw [← mul_sub,← sub_mul,abs_mul,abs_mul] at hh
  have h₁ := mul_le_mul (hχ x) h (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul (hc x y) (hbound y) (abs_nonneg _) (mul_nonneg C.coe_nonneg (abs_nonneg _))
  dsimp [L]; nlinarith only [hh,h₁,h₂]

end Muskat.Proof
