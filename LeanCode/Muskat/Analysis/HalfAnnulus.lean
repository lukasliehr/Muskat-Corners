module

public import Muskat.Analysis.Halfplane

@[expose] public section

/-! Harmonic comparison near an isolated boundary point of the half-plane. -/

noncomputable section
open Set Filter Metric InnerProductSpace

namespace Muskat.Proof

/-- A harmonic polynomial that vanishes at the origin and is at least one on
the lower unit semicircle. -/
def halfDiskBarrier (z : ℂ) : ℝ := (z^2 + 2 * Complex.I*z).re

theorem halfDiskBarrier_continuous : Continuous halfDiskBarrier := by
  unfold halfDiskBarrier
  fun_prop

theorem halfDiskBarrier_harmonic (z : ℂ) : HarmonicAt halfDiskBarrier z :=
  (show AnalyticAt ℂ (fun z : ℂ => z^2+2*Complex.I*z) z by fun_prop).harmonicAt_re

theorem halfDiskBarrier_eq (z : ℂ) :
    halfDiskBarrier z = z.re^2 - z.im^2 - 2*z.im := by
  simp [halfDiskBarrier, pow_two, Complex.mul_re, Complex.mul_im, sub_eq_add_neg]

theorem halfDiskBarrier_nonneg {z : ℂ} (h : z.im ≤ 0) (hn : ‖z‖ ≤ 1) : 0 ≤ halfDiskBarrier z := by
  rw [halfDiskBarrier_eq]
  have hi := (abs_le.mp ((Complex.abs_im_le_norm z).trans hn)).1
  nlinarith [mul_nonneg (neg_nonneg.mpr h) (show 0 ≤ z.im + 2 by linarith), sq_nonneg z.re]

theorem halfDiskBarrier_circle {z : ℂ} (h : z.im ≤ 0) (hn : ‖z‖ = 1) : 1 ≤ halfDiskBarrier z := by
  rw [halfDiskBarrier_eq]
  have hi := (abs_le.mp ((Complex.abs_im_le_norm z).trans hn.le)).1
  have H := Complex.sq_norm_sub_sq_re z
  rw [hn] at H
  nlinarith [mul_nonneg (neg_nonneg.mpr h) (show 0 ≤ z.im+1 by linarith)]

/-- Bound a harmonic function by its trace on the straight sides and a uniform
bound on the two semicircles. Both radii occur explicitly. -/
theorem halfAnnulus_bound {u : ℂ → ℝ} {M ε δ R : ℝ} (hM : 0 ≤ M) (hε : 0 ≤ ε)
    (hδ : 0 < δ) (hR : 0 < R)
    (hu : HarmonicOnNhd u {w | w.im < 0})
    (hc : ContinuousOn u {w | w.im ≤ 0 ∧ w ≠ 0})
    (hm : ∀ w : ℂ, w.im ≤ 0 → w ≠ 0 → u w ≤ M)
    (hside : ∀ x : ℝ, δ ≤ |x| → |x| ≤ R → u (x : ℂ) ≤ ε)
    {z : ℂ} (hi : z.im < 0) (hin : δ < ‖z‖) (hout : ‖z‖ < R) :
    u z ≤ ε + M * (halfDiskBarrier (z/(R : ℂ)) + halfDiskBarrier (-(δ : ℂ)/z)) := by
  let V := {w : ℂ | w.im < 0 ∧ δ < ‖w‖ ∧ ‖w‖ < R}
  have ho : IsOpen V := (isOpen_lt Complex.continuous_im continuous_const).inter
    ((isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const))
  have hb : Bornology.IsBounded V := (isBounded_ball (x := (0 : ℂ)) (r := R)).subset
    (fun w hw => mem_ball_zero_iff.mpr hw.2.2)
  have hcl : closure V ⊆ {w : ℂ | w.im ≤ 0 ∧ δ ≤ ‖w‖ ∧ ‖w‖ ≤ R} := by
    refine closure_minimal ?_ ?_
    · intro w hw
      exact ⟨hw.1.le,hw.2.1.le,hw.2.2.le⟩
    exact (isClosed_le Complex.continuous_im continuous_const).inter
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
  have hn {w : ℂ} (hw : w ∈ closure V) : w ≠ 0 := norm_pos_iff.mp (hδ.trans_le (hcl hw).2.1)
  let A (w : ℂ) := w/(R : ℂ)
  let B (w : ℂ) := -(δ : ℂ)/w
  let v (w : ℂ) := ε + M * (halfDiskBarrier (A w)+halfDiskBarrier (B w))
  have hCA : Continuous A := continuous_id.div_const _
  have hCB : ContinuousOn B (closure V) := continuousOn_const.div continuousOn_id (fun _ hw => hn hw)
  have hcv : ContinuousOn v (closure V) := continuousOn_const.add (continuousOn_const.mul
    ((halfDiskBarrier_continuous.comp hCA).continuousOn.add (halfDiskBarrier_continuous.comp_continuousOn hCB)))
  have hv : HarmonicOnNhd v V := by
    intro w hw
    have H (F : ℂ → ℂ) (hF : AnalyticAt ℂ F w) : HarmonicAt (halfDiskBarrier ∘ F) w :=
      (show AnalyticAt ℂ (fun z => (F z)^2+2*Complex.I*F z) w by fun_prop).harmonicAt_re
    exact (harmonicAt_const ε).add (((H A (by dsimp [A]; fun_prop)).add (H B
      (analyticAt_const.div analyticAt_id (hn (subset_closure hw))))).const_smul (c := M))
  have hcU := hc.mono (show closure V ⊆ {w : ℂ | w.im ≤ 0 ∧ w ≠ 0} from
    fun _ hw => ⟨(hcl hw).1,hn hw⟩)
  apply boundedHarmonicComparison_of_harmonic hcU (hu.mono (fun _ h => h.1)) V ho hb Subset.rfl v hcv hv _ z ⟨hi,hin,hout⟩
  intro w hw
  have hwC := frontier_subset_closure hw
  have ⟨hwi,hwin,hwout⟩ := hcl hwC
  have hiA : (A w).im ≤ 0 := by
    simp [A, Complex.div_ofReal_im, div_nonpos_of_nonpos_of_nonneg hwi hR.le]
  have hiB : (B w).im ≤ 0 := by
    simp [B, Complex.div_im]
    exact div_nonneg (neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hδ.le hwi)) (Complex.normSq_nonneg _)
  have hnA : ‖A w‖ = ‖w‖/R := by simp [A, abs_of_pos hR]
  have hnB : ‖B w‖ = δ/‖w‖ := by simp [B, abs_of_pos hδ]
  have hA := halfDiskBarrier_nonneg hiA (by rw [hnA, div_le_one hR]; exact hwout)
  have hB := halfDiskBarrier_nonneg hiB (by rw [hnB, div_le_one (hδ.trans_le hwin)]; exact hwin)
  change u w ≤ ε + M * (halfDiskBarrier (A w)+halfDiskBarrier (B w))
  by_cases h : w.im = 0
  · have hre : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h)
    have hside' : u w ≤ ε := by
      nth_rw 1 [hre] at hwin hwout ⊢
      simpa using hside w.re (by simpa using hwin) (by simpa using hwout)
    linarith [mul_nonneg hM (add_nonneg hA hB)]
  · have hnot := (ho.frontier_eq ▸ hw : w ∈ closure V \ V).2
    have H : 1 ≤ halfDiskBarrier (A w)+halfDiskBarrier (B w) := by
      rcases lt_or_eq_of_le hwin with hinner | hinner
      · have ho' : ‖w‖ = R := hwout.eq_of_not_lt (fun hr' => hnot ⟨lt_of_le_of_ne hwi h,hinner,hr'⟩)
        have := halfDiskBarrier_circle hiA (by rw [hnA,ho',div_self hR.ne'])
        linarith
      · have := halfDiskBarrier_circle hiB (by rw [hnB,← hinner,div_self hδ.ne'])
        linarith
    linarith [mul_le_mul_of_nonneg_left H hM, hm w hwi (hn hwC)]

/-- A uniformly bounded family of harmonic approximants inherits its common limiting
trace at the origin. No individual approximant has to be defined continuously there. -/
theorem tendsto_halfPlane_tip_of_approx {ι : Type*} {l : Filter ι} [l.NeBot]
    {u : ι → ℂ → ℝ} {f : ℂ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu : ∀ᶠ i in l, HarmonicOnNhd (u i) {w | w.im < 0} ∧
      ContinuousOn (u i) {w | w.im ≤ 0 ∧ w ≠ 0} ∧ ∀ w : ℂ, w.im ≤ 0 → w ≠ 0 → |u i w| ≤ M)
    (hlim : ∀ z : ℂ, z.im < 0 → Tendsto (fun i => u i z) l (nhds (f z)))
    (hs : ∀ ε > 0, ∃ R > 0, ∀ δ > 0, ∀ᶠ i in l, ∀ x : ℝ,
      δ ≤ |x| → |x| ≤ R → |u i (x : ℂ)| ≤ ε) :
    Tendsto f (nhdsWithin 0 {w : ℂ | w.im < 0}) (nhds 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨R,hR,hside⟩ := hs (ε/2) (half_pos hε)
  have hc : Continuous (fun z : ℂ => M * halfDiskBarrier (z / (R : ℂ))) :=
    continuous_const.mul (halfDiskBarrier_continuous.comp (continuous_id.div_const _))
  have hz0 : M * halfDiskBarrier ((0 : ℂ)/(R : ℂ)) < ε / 2 := by
    simpa [halfDiskBarrier] using half_pos hε
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (ball_mem_nhds (0 : ℂ) hR),
    nhdsWithin_le_nhds (hc.continuousAt (Iio_mem_nhds hz0))] with z hi hout hnear
  change z.im < 0 at hi
  change M * halfDiskBarrier (z/(R : ℂ)) < ε/2 at hnear
  have hn : z ≠ 0 := fun h => by simp [h] at hi
  have hor := mem_ball_zero_iff.mp hout
  have hest (δ : ℝ) (hδ : 0 < δ) (hin : δ < ‖z‖) :
      |f z| ≤ ε/2 + M * (halfDiskBarrier (z/(R : ℂ)) + halfDiskBarrier (-(δ : ℂ)/z)) := by
    apply le_of_tendsto (hlim z hi).abs
    filter_upwards [hu, hside δ hδ] with i Hui hsi
    apply abs_le.mpr
    constructor
    · apply neg_le.mp
      exact halfAnnulus_bound (u := -u i) hM (half_pos hε).le hδ hR Hui.1.neg Hui.2.1.neg
        (fun w hw hn => neg_le.mp (abs_le.mp (Hui.2.2 w hw hn)).1)
        (fun x hx hR' => neg_le.mp (abs_le.mp (hsi x hx hR')).1) hi hin hor
    · exact halfAnnulus_bound hM (half_pos hε).le hδ hR Hui.1 Hui.2.1
        (fun w hw hn => (abs_le.mp (Hui.2.2 w hw hn)).2)
        (fun x hx hR' => (abs_le.mp (hsi x hx hR')).2) hi hin hor
  have hC : Continuous (fun δ : ℝ => ε/2 + M * (halfDiskBarrier (z/(R : ℂ)) +
      halfDiskBarrier (-(δ : ℂ)/z))) :=
    continuous_const.add (continuous_const.mul (continuous_const.add
      (halfDiskBarrier_continuous.comp (Complex.continuous_ofReal.neg.div_const _))))
  have H := ge_of_tendsto (hC.continuousAt (x := 0)).continuousWithinAt.tendsto
    (show ∀ᶠ (δ : ℝ) in nhdsWithin (0 : ℝ) (Ioi (0 : ℝ)),
      |f z| ≤ ε/2 + M * (halfDiskBarrier (z/(R : ℂ))+halfDiskBarrier (-(δ : ℂ)/z)) from by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < ‖z‖ from norm_pos_iff.mpr hn))]
        with δ hpos hsmall using hest δ hpos hsmall)
  have H₀ : halfDiskBarrier 0 = 0 := by simp [halfDiskBarrier]
  simp only [Complex.ofReal_zero, neg_zero, zero_div, H₀, add_zero] at H
  rw [Real.dist_eq, sub_zero]
  linarith

end Muskat.Proof
