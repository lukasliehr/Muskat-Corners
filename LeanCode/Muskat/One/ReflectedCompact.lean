module

public import Muskat.One.ExteriorArea
public import Muskat.One.PinnedSections

@[expose] public section

/-! Compact controls for a fixed pin, used in the two Green limit passages. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- An individual pinned positive set leaves an entire central strip empty,
including its real boundary. -/
theorem reflected_central_strip {y R e s : ℝ} (hy : 0 < y) (he : 0 < e) (he' : e ≤ 1/2)
    (hg : Continuous (rescaleGraph g (C.F 0) (C.rayRadius y)))
    {b : RealField} (V : DiskObstacle e s b) {β : ℝ} (hβ : β ≤ 1)
    (hfar : ∀ z ∈ upperRect R 0, β*|z.re| ≤ z.im → V.value ((C.scaledChart hy).reflectedMap z) = 0) :
    ∃ d > 0, ∀ z ∈ upperRect R 0, 0 < V.value ((C.scaledChart hy).reflectedMap z) → d ≤ |z.re| := by
  let Ξ := (C.scaledChart hy).reflectedMap
  have hc : Continuous Ξ := (C.scaledChart hy).reflectedMap_continuous hg
  have h0 : Ξ 0 = 0 := by
    change (C.scaledChart hy).reflectedMap (0:ℂ) = _
    exact ((C.scaledChart hy).reflectedMap_on_real 0).trans ((C.scaledChart_apply hy 0).trans (C.scaledMap_zero y))
  obtain ⟨d,hd,H⟩ := Metric.mem_nhds_iff.mp
    (hc.continuousAt.preimage_mem_nhds (show ball (0:ℂ) e ∈ 𝓝 (Ξ 0) by rw [h0]; exact ball_mem_nhds 0 he))
  refine ⟨d/2,half_pos hd,?_⟩
  intro z hz hpos
  have hthr : z.im < β*|z.re| := lt_of_not_ge (fun h => hpos.ne' (hfar z hz h))
  have hn := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_nonneg hz.2.2.1] at hn
  have hez : d ≤ ‖z‖ := by
    by_contra! h
    have hh := mem_ball_zero_iff.mp (H (mem_ball_zero_iff.mpr h))
    have hz' := V.boundary (Ξ z) (fun h' => hh.not_ge h'.1.le)
    rw [capLift_inner s (hh.le.trans he')] at hz'
    exact hpos.ne' hz'
  linarith [mul_le_of_le_one_left (abs_nonneg z.re) hβ]

theorem scaled_compact_stretch {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {y R d : ℝ} (hy : 0 < y), y*R ≤ r → 0 < d → ∃ M > 0,
      ∀ {w : ℂ}, w ∈ upperRect R 0 → d ≤ |w.re| → 0 < w.im → ‖deriv (C.scaledMap y) (conj w)‖ ≤ M := by
  obtain ⟨r,hr,H⟩ := C.compact_flank_bounds hg hs
  refine ⟨r,hr,?_⟩
  intro y R d hy hyr hd
  let J := {x : ℝ | d ≤ |x| ∧ |x| ≤ R}
  have hJ : IsCompact J := (isCompact_closedBall (0:ℝ) R).of_isClosed_subset
    ((isClosed_le continuous_const continuous_abs).inter (isClosed_le continuous_abs continuous_const))
    (fun u hu => mem_closedBall_zero_iff.mpr hu.2)
  let K := (fun x : ℝ => y*x) '' J
  obtain ⟨T,hT,M,hM,hbound⟩ := H (K := K) (hJ.image (f := fun x : ℝ => y*x) (by fun_prop)) (by
    rintro z ⟨u,hu,rfl⟩
    change 0 < |y*u| ∧ |y*u| ≤ r
    rw [abs_mul,abs_of_pos hy]
    exact ⟨mul_pos hy (hd.trans_le hu.1),(mul_le_mul_of_nonneg_left hu.2 hy.le).trans hyr⟩)
  let E := Complex.equivRealProdCLM.symm
  let A := E '' (Icc (-R) R ×ˢ Icc (T/y) R)
  have hc : IsCompact A := (isCompact_Icc.prod isCompact_Icc).image E.continuous
  have hh (w : ℂ) (hw : w ∈ A) : (conj w).im < 0 := by
    rcases hw with ⟨⟨u,v⟩,hp,rfl⟩
    exact neg_lt_zero.mpr ((div_pos hT hy).trans_le hp.2.1)
  have hD : ContinuousOn (fun w : ℂ => ‖deriv (C.scaledMap y) (conj w)‖) A := fun w hw =>
    (((C.scaledMap_analytic hy).deriv _ (hh w hw)).continuousAt.comp
      Complex.continuous_conj.continuousAt).norm.continuousWithinAt
  obtain ⟨N,hN⟩ := hc.bddAbove_image hD
  let B := y*M/C.rayRadius y
  have hB : 0 < B := div_pos (mul_pos hy hM) (C.rayRadius_positive hy)
  refine ⟨max N B,hB.trans_le (le_max_right ..),?_⟩
  intro w hw hdx ht
  rcases le_or_gt (T/y) w.im with hfar | hnear
  · apply (hN (mem_image_of_mem _ (show w ∈ A from ⟨(w.re,w.im),⟨⟨hw.1,hw.2.1⟩,⟨hfar,hw.2.2.2⟩⟩,rfl⟩))).trans (le_max_left ..)
  · apply le_trans _ (le_max_right ..)
    rw [C.scaledMap_deriv hy (neg_lt_zero.mpr ht),norm_div,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos (C.rayRadius_positive hy)]
    apply div_le_div_of_nonneg_right _ (C.rayRadius_positive hy).le
    apply mul_le_mul_of_nonneg_left _ hy.le
    have he : (y:ℂ)*conj w = ⟨y*w.re,-(y*w.im)⟩ := by apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]
    rw [he]
    exact (hbound (y*w.re) (mem_image_of_mem _ (show w.re ∈ J from
      ⟨hdx,abs_le.mpr ⟨by linarith [hw.1],hw.2.1⟩⟩)) (y*w.im) (mul_pos hy ht)
        (by linarith [(lt_div_iff₀ hy).mp hnear, mul_comm y w.im])).2

end Muskat.Proof.CornerChart
