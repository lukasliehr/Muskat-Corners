import Muskat.Analysis.Weak
import Muskat.Analysis.Halfplane

/-! Mollification of weak subsolutions and the maximum principle. -/

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric ContinuousLinearMap
open scoped ENNReal ContDiff Topology Distributions Convolution Laplacian

namespace Muskat.Proof

/-- At a local maximum the second derivative in every real direction is nonpositive. -/
theorem hessian_nonpos_at_localMax {u : ℂ → ℝ} {a : ℂ} (hu : ContDiffAt ℝ 2 u a)
    (hm : IsLocalMax u a) (v : ℂ) : (fderiv ℝ (fderiv ℝ u) a v) v ≤ 0 := by
  let l (t : ℝ) := a + t • v
  have dl (t : ℝ) : HasDerivAt l v t := by
    simpa [l] using ((hasDerivAt_id t).smul_const v).const_add a
  have hl : Tendsto l (𝓝 0) (𝓝 a) := by simpa [l] using (dl 0).continuousAt.tendsto
  have hmax : IsLocalMax (u ∘ l) 0 := by
    apply IsLocalMax.comp_continuous _ (dl 0).continuousAt
    simpa [l] using hm
  have hd : deriv (u ∘ l) =ᶠ[𝓝 0] fun t => fderiv ℝ u (l t) v := by
    filter_upwards [hl (hu.eventually (by norm_num))] with t ht
    change ContDiffAt ℝ 2 u (l t) at ht
    exact ((ht.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (dl t)).deriv
  have df : DifferentiableAt ℝ (fderiv ℝ u) (l 0) := by
    simpa [l] using (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have d₂ : deriv (deriv (u ∘ l)) 0 = (fderiv ℝ (fderiv ℝ u) a v) v := by
    rw [hd.deriv_eq]
    have H := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp (l 0)
      df.hasFDerivAt).comp_hasDerivAt 0 (dl 0)
    simpa [l, Function.comp_def] using H.deriv
  by_contra! hpos
  have hc : ContinuousAt (u ∘ l) 0 :=
    (show ContinuousAt u (l 0) by simpa [l] using hu.continuousAt).comp (dl 0).continuousAt
  have hmin := isLocalMin_of_deriv_deriv_pos (d₂ ▸ hpos) hmax.deriv_eq_zero hc
  have heq : u ∘ l =ᶠ[𝓝 0] fun _ => (u ∘ l) 0 := by
    filter_upwards [hmax, hmin] with t ht ht' using le_antisymm ht ht'
  have := heq.deriv.deriv_eq
  simp at this
  linarith

theorem laplacian_nonpos_at_localMax {u : ℂ → ℝ} {a : ℂ} (hu : ContDiffAt ℝ 2 u a)
    (hm : IsLocalMax u a) : (Δ u) a ≤ 0 := by
  simpa [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply] using
    add_nonpos (hessian_nonpos_at_localMax hu hm 1) (hessian_nonpos_at_localMax hu hm Complex.I)

private def directional (v : ℂ) (k : ℂ → ℝ) (x : ℂ) := fderiv ℝ k x v

private theorem directional_contDiff {k : ℂ → ℝ} (hk : ContDiff ℝ 2 k) (v : ℂ) :
    ContDiff ℝ 1 (directional v k) :=
  (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hk.fderiv_right (by norm_num))

private theorem directional_support {k : ℂ → ℝ} (hc : HasCompactSupport k) (v : ℂ) :
    HasCompactSupport (directional v k) :=
  (hc.fderiv ℝ).comp_left (g := ContinuousLinearMap.apply ℝ ℝ v) (map_zero _)

private theorem directional_convolution {u k : ℂ → ℝ} (hu : LocallyIntegrable u)
    (hk : ContDiff ℝ 1 k) (hc : HasCompactSupport k) (v : ℂ) :
    directional v (u ⋆[lsmul ℝ ℝ] k) = u ⋆[lsmul ℝ ℝ] directional v k := by
  let L := lsmul ℝ ℝ (E := ℝ)
  funext x
  rw [directional, (hc.hasFDerivAt_convolution_right L hu hk x).fderiv]
  have hi := (hc.fderiv ℝ).convolutionExists_right (L.precompR ℂ) hu
    (hk.continuous_fderiv one_ne_zero) x
  exact ContinuousLinearMap.integral_apply hi v

private theorem directional_two {k : ℂ → ℝ} (hk : ContDiffAt ℝ 2 k x) (v : ℂ) :
    directional v (directional v k) x = fderiv ℝ (fderiv ℝ k) x v v := by
  have hd := (hk.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have H := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x hd.hasFDerivAt).fderiv
  have Hv := congrArg (fun A : ℂ →L[ℝ] ℝ => A v) H
  exact Hv

private theorem laplacian_directional {k : ℂ → ℝ} (hk : ContDiffAt ℝ 2 k x) :
    (Δ k) x = directional 1 (directional 1 k) x +
      directional Complex.I (directional Complex.I k) x := by
  simp [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, directional_two hk]

/-- Moving the two derivatives onto the compact kernel. -/
theorem laplacian_convolution_right {u k : ℂ → ℝ} (hu : LocallyIntegrable u)
    (hk : ContDiff ℝ 2 k) (hc : HasCompactSupport k) (x : ℂ) :
    (Δ (u ⋆[lsmul ℝ ℝ] k)) x = ∫ y, u y * (Δ k) (x-y) := by
  have hC : ContDiff ℝ 2 (u ⋆[lsmul ℝ ℝ] k) := hc.contDiff_convolution_right _ hu hk
  have hInt (v : ℂ) : Integrable (fun y => u y * directional v (directional v k) (x-y)) :=
    (directional_support (directional_support hc v) v).convolutionExists_right (lsmul ℝ ℝ) hu
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
        ((directional_contDiff hk v).continuous_fderiv one_ne_zero)) x
  rw [laplacian_directional hC.contDiffAt]
  simp_rw [directional_convolution hu (hk.of_le (by norm_num) : ContDiff ℝ 1 k) hc,
    directional_convolution hu (directional_contDiff hk _) (directional_support hc _),
    laplacian_directional hk.contDiffAt, mul_add]
  exact (integral_add (hInt 1) (hInt Complex.I)).symm

/-- Reflection about a point and translation preserve the real Laplacian. -/
theorem laplacian_const_sub_comp {k : ℂ → ℝ} (hk : ContDiff ℝ 2 k) (x y : ℂ) :
    (Δ (fun z => k (x-z))) y = (Δ k) (x-y) := by
  let l (z : ℂ) := x-z
  have dl (z : ℂ) : HasFDerivAt l (-(ContinuousLinearMap.id ℝ ℂ)) z := by
    simpa [l] using (hasFDerivAt_id z).const_sub x
  have hD : fderiv ℝ (fun z => k (x-z)) = fun z => -fderiv ℝ k (l z) := by
    funext z
    simpa [Function.comp_def, l] using (((hk.differentiable (by norm_num)) (l z)).hasFDerivAt.comp z (dl z)).fderiv
  have h₂ := ((((hk.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero
    (l y)).hasFDerivAt.comp y (dl y)).neg).fderiv
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, hD]
  simpa [l, Function.comp_def, Pi.neg_def] using congrArg (fun A : ℂ →L[ℝ] ℂ →L[ℝ] ℝ =>
    A 1 1 + A Complex.I Complex.I) h₂

theorem mollifier_subharmonic {U : Set ℂ} {u : ℂ → ℝ} (hu : LocallyIntegrable u)
    (hs : WeakSubharmonic U u) (b : ContDiffBump (0 : ℂ)) {x : ℂ}
    (hx : closedBall x b.rOut ⊆ U) : 0 ≤ (Δ (u ⋆[lsmul ℝ ℝ] b.normed volume)) x := by
  let φ (y : ℂ) := b.normed volume (x-y)
  have hc : ContDiff ℝ ∞ φ := b.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hball : tsupport φ ⊆ closedBall x b.rOut := by
    apply closure_minimal _ isClosed_closedBall
    intro z hz
    change x-z ∈ Function.support (b.normed volume) at hz
    rw [b.support_normed_eq] at hz
    rw [mem_ball, dist_zero_right] at hz
    simpa [mem_closedBall, dist_eq_norm_sub, norm_sub_rev] using hz.le
  have htest : IsTestOn U φ :=
    ⟨hc, (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hball, hball.trans hx⟩
  have h := hs φ htest (fun y => b.nonneg_normed (x-y))
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)] at h
  · rw [laplacian_convolution_right hu (b.contDiff_normed (n := 2)) b.hasCompactSupport_normed]
    simpa only [φ, laplacian_const_sub_comp (b.contDiff_normed (n := 2))] using h
  · apply mul_eq_zero_of_right
    apply image_eq_zero_of_notMem_tsupport
    exact fun hy' => hy (htest.2.2 (tsupport_laplacian_subset φ hy'))

/-- A nonnegative distributional Laplacian gives smooth subsolutions arbitrarily
close to the given function on each compact subset of a bounded open set. -/
theorem weakSubharmonic_approx {V K : Set ℂ} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    (hK : IsCompact K) (hKV : K ⊆ V) {u : ℂ → ℝ} (hc : ContinuousOn u (closure V))
    (hs : WeakSubharmonic V u) {ε : ℝ} (hε : 0 < ε) :
    ∃ v : ℂ → ℝ, ContDiff ℝ 2 v ∧ ∀ x ∈ K, |v x - u x| ≤ ε ∧ 0 ≤ (Δ v) x := by
  let w := V.indicator u
  have hw (z : ℂ) (hz : z ∈ V) : w z = u z := indicator_of_mem hz _
  have hi : Integrable w := ((hc.integrableOn_compact hb.isCompact_closure).mono_set
    subset_closure).integrable_indicator hV.measurableSet
  have hsw := hs.congr hV.measurableSet (fun z hz => (hw z hz).symm)
  obtain ⟨ρ, hρ, hρV⟩ := hK.exists_cthickening_subset_open hV hKV
  obtain ⟨δ, hδ, hδu⟩ := Metric.uniformContinuousOn_iff.mp
    (hb.isCompact_closure.uniformContinuousOn_of_continuous hc) ε hε
  let r := min ρ δ
  have hr : 0 < r := lt_min hρ hδ
  let b : ContDiffBump (0 : ℂ) := ⟨r / 2, r, by positivity, by linarith⟩
  let v := w ⋆[lsmul ℝ ℝ] b.normed volume
  refine ⟨v, b.hasCompactSupport_normed.contDiff_convolution_right _ hi.locallyIntegrable
    (b.contDiff_normed (n := 2)), ?_⟩
  intro x hx
  have hball : closedBall x b.rOut ⊆ V :=
    (closedBall_subset_closedBall (min_le_left ρ δ)).trans
      ((closedBall_subset_cthickening hx ρ).trans hρV)
  refine ⟨?_, mollifier_subharmonic hi.locallyIntegrable hsw b hball⟩
  have heq : v x = (b.normed volume ⋆[lsmul ℝ ℝ] w) x := by
    change (w ⋆[lsmul ℝ ℝ] b.normed volume) x = _
    rw [convolution_eq_swap]
    exact integral_congr_ae (ae_of_all _ (fun y => mul_comm _ _))
  have he := b.dist_normed_convolution_le hi.aestronglyMeasurable (x₀ := x) (ε := ε) (by
    intro y hy
    have hyV := hball (ball_subset_closedBall hy)
    rw [hw y hyV, hw x (hKV hx)]
    exact (hδu y (subset_closure hyV) x (subset_closure (hKV hx))
      ((mem_ball.mp hy).trans_le (min_le_right ρ δ))).le)
  rwa [← heq, hw x (hKV hx), Real.dist_eq] at he

theorem laplacian_re_sq (z : ℂ) : (Δ (fun w : ℂ => w.re ^ 2)) z = 2 := by
  have D : fderiv ℝ (fun w : ℂ => w.re ^ 2) = fun w => (2 * w.re) • Complex.reCLM := by
    funext w
    have H := ((hasDerivAt_pow 2 w.re).comp_hasFDerivAt w
      (Complex.reCLM.hasFDerivAt (x := w))).fderiv
    simpa [Function.comp_def] using H
  have H := ((Complex.reCLM.hasFDerivAt (x := z)).const_mul 2).smul_const Complex.reCLM
  simp only [laplacian_eq_iteratedFDeriv_complexPlane, iteratedFDeriv_two_apply, D]
  have HD := H.fderiv
  change fderiv ℝ (fun w : ℂ => (2 * Complex.reCLM w) • Complex.reCLM) z 1 1 +
    fderiv ℝ (fun w : ℂ => (2 * Complex.reCLM w) • Complex.reCLM) z Complex.I Complex.I = 2
  rw [HD]
  change (2 * (1 : ℂ).re) * (1 : ℂ).re +
    (2 * Complex.I.re) * Complex.I.re = 2
  norm_num

/-- Weak subsolutions obey harmonic comparison on every bounded open subdomain. -/
theorem boundedHarmonicComparison_of_weakSubharmonic {u : ℂ → ℝ} {U : Set ℂ}
    (hu : ContinuousOn u (closure U)) (hs : WeakSubharmonic U u) :
    BoundedHarmonicComparison u U := by
  intro V hV hb hVU h hh hhar hbdy z hz
  by_contra! hpos
  let d (w : ℂ) := u w - h w
  have hc := hu.mono (closure_mono hVU)
  have hd : ContinuousOn d (closure V) := hc.sub hh
  let ε := d z / 8
  have hε : 0 < ε := by dsimp [ε, d]; linarith
  have hz8 : d z = 8 * ε := by dsimp [ε]; ring
  let K := closure V ∩ d ⁻¹' Ici (2 * ε)
  have hK : IsCompact K := hb.isCompact_closure.of_isClosed_subset
    (hd.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici) inter_subset_left
  have hKV : K ⊆ V := by
    intro w hw
    by_contra hw'
    have hfr := hbdy w (hV.frontier_eq ▸ ⟨hw.1, hw'⟩)
    have hval : 2 * ε ≤ u w - h w := hw.2
    linarith
  have hzK : z ∈ K := ⟨subset_closure hz, by change 2 * ε ≤ d z; linarith⟩
  obtain ⟨v, hvc, hv⟩ := weakSubharmonic_approx hV hb hK hKV hc (hs.mono hVU) hε
  let q (w : ℂ) := w.re ^ 2
  have hq : ContDiff ℝ 2 q := Complex.reCLM.contDiff.pow 2
  obtain ⟨y, _, hy⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ hq.continuous.continuousOn
  have hq0 (w : ℂ) : 0 ≤ q w := sq_nonneg _
  let η := ε / (q y + 1)
  have hy0 : 0 < q y + 1 := by linarith [hq0 y]
  have hη : 0 < η := div_pos hε hy0
  have hηy : η * q y ≤ ε := by
    dsimp [η]
    rw [div_mul_eq_mul_div, div_le_iff₀ hy0]
    linarith
  let F : ℂ → ℝ := (v - h) + η • q
  have hcF : ContinuousOn F K := (hvc.continuous.continuousOn.sub
    (hh.mono (fun _ hw => hw.1))).add (hq.continuous.const_smul η).continuousOn
  obtain ⟨x, hx, hm⟩ := hK.exists_isMaxOn ⟨z, hzK⟩ hcF
  have hxV := hKV hx
  have hx2 : 2 * ε < d x := by
    have H := hm hzK
    change v z - h z + η * q z ≤ v x - h x + η * q x at H
    have h1 := (abs_le.mp (hv z hzK).1).1
    have h2 := (abs_le.mp (hv x hx).1).2
    have h3 := mul_le_mul_of_nonneg_left (hy hx) hη.le
    dsimp [d] at hz8 ⊢
    linarith [mul_nonneg hη.le (hq0 z)]
  have nh : closure V ∈ 𝓝 x := mem_of_superset (hV.mem_nhds hxV) subset_closure
  have hnK : K ∈ 𝓝 x := by
    apply inter_mem nh
    exact (hd.continuousAt nh) (Ici_mem_nhds hx2)
  have hvcx := hvc.contDiffAt (x := x)
  obtain ⟨hhcx, hzlap⟩ := hhar x hxV
  have hqs : ContDiffAt ℝ 2 (η • q) x := hq.contDiffAt.const_smul η
  have hF := laplacian_nonpos_at_localMax ((hvcx.sub hhcx).add hqs) (hm.isLocalMax hnK)
  have hdiff : ContDiffAt ℝ 2 (v-h) x := hvcx.sub hhcx
  change (Δ ((v-h) + η • q)) x ≤ 0 at hF
  have hlq : (Δ q) x = 2 := laplacian_re_sq x
  rw [hdiff.laplacian_add hqs, hvcx.laplacian_sub hhcx,
    laplacian_smul η hq.contDiffAt, hzlap.self_of_nhds, hlq] at hF
  change (Δ v) x - 0 + η * 2 ≤ 0 at hF
  linarith [(hv x hx).2]

theorem weak_bounded_maximum {V : Set ℂ} {u : ℂ → ℝ} (hV : IsOpen V) (hb : Bornology.IsBounded V)
    (hu : ContinuousOn u (closure V)) (hs : WeakSubharmonic V u)
    (hf : ∀ z ∈ frontier V, u z ≤ 0) : ∀ z ∈ V, u z ≤ 0 :=
  boundedHarmonicComparison_of_weakSubharmonic hu hs V hV hb Subset.rfl (fun _ => 0)
    continuousOn_const (fun _ _ => harmonicAt_const _) hf

/-- Maximum principle below a horizontal line for a bounded-above weak subsolution. -/
theorem weak_halfplane_maximum {U : Set ℂ} {u : ℂ → ℝ} {Y M : ℝ} (hU : IsOpen U)
    (hY : ∀ z ∈ U, z.im ≤ Y) (hM : ∀ z ∈ U, u z ≤ M)
    (hc : ContinuousOn u (closure U)) (hs : WeakSubharmonic U u)
    (hb : ∀ z ∈ frontier U, u z ≤ 0) : ∀ x ∈ U, u x ≤ 0 := by
  apply halfplane_of_bounded_comparison hU hY (M := max 0 M) _ hb
    (boundedHarmonicComparison_of_weakSubharmonic hc hs)
  intro z hz
  by_cases hi : z ∈ U
  · exact (hM z hi).trans (le_max_right _ _)
  · exact (hb z (hU.frontier_eq ▸ ⟨hz, hi⟩)).trans (le_max_left _ _)

/-- A logarithmic harmonic majorant transfers strict negativity from the center
of a disk to every interior point. -/
theorem neg_on_ball_of_neg_center {U : Set ℂ} {u : ℂ → ℝ} {c : ℂ} {R : ℝ}
    (hU : IsOpen U) (hc : ContinuousOn u U) (hcomp : BoundedHarmonicComparison u U)
    (hn : ∀ x ∈ U, u x ≤ 0) (hB : closedBall c R ⊆ U) (h0 : u c < 0) :
    ∀ x ∈ ball c R, u x < 0 := by
  intro x hx
  by_cases he : x = c
  · simpa [he] using h0
  have hd : 0 < dist x c := dist_pos.mpr he
  have hR : dist x c < R := mem_ball.mp hx
  have hcU := hB (mem_closedBall_self (hd.trans hR).le)
  have hc' := hc.continuousAt (hU.mem_nhds hcU)
  obtain ⟨s, hs, hslt⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hc' (Iio_mem_nhds (show u c < u c / 2 by linarith)))
  let r := min s (dist x c / 2)
  have hr : 0 < r := lt_min hs (half_pos hd)
  have hrx : r < dist x c := (min_le_right _ _).trans_lt (half_lt_self hd)
  let A := ball c R ∩ (closedBall c r)ᶜ
  have hA : IsOpen A := isOpen_ball.inter isClosed_closedBall.isOpen_compl
  have hAc : closure A ⊆ closedBall c R :=
    closure_minimal (inter_subset_left.trans ball_subset_closedBall) isClosed_closedBall
  have hAr : closure A ⊆ {w | r ≤ dist w c} :=
    closure_minimal (fun w hw => le_of_lt (lt_of_not_ge (show ¬ dist w c ≤ r from hw.2)))
      (isClosed_le continuous_const (continuous_id.dist continuous_const))
  let D := Real.log R - Real.log r
  have hD : 0 < D := sub_pos.mpr (Real.log_lt_log hr (hrx.trans hR))
  let k := -(u c / 2) / D
  have hk : 0 < k := div_pos (by linarith) hD
  have hkD : k * D = -(u c / 2) := div_mul_cancel₀ _ hD.ne'
  let H (w : ℂ) := k * (Real.log ‖w-c‖ - Real.log R)
  have hne (w : ℂ) (hw : w ∈ closure A) : ‖w-c‖ ≠ 0 := by
    rw [← dist_eq_norm]
    exact (hr.trans_le (hAr hw)).ne'
  have hCH : ContinuousOn H (closure A) := continuousOn_const.mul
    (((continuous_id.sub continuous_const).norm.continuousOn.log hne).sub continuousOn_const)
  have hHH : HarmonicOnNhd H A := by
    intro w hw
    have hlog := AnalyticAt.harmonicAt_log_norm (f := fun z : ℂ => z-c)
      (by fun_prop : AnalyticAt ℂ _ w) (norm_ne_zero_iff.mp (hne w (subset_closure hw)))
    exact (hlog.sub (harmonicAt_const _)).const_smul (c := k)
  have hbd (w : ℂ) (hw : w ∈ frontier A) : u w ≤ H w := by
    rcases frontier_inter_subset _ _ hw with ho | hi
    · have heq := mem_sphere.mp (frontier_ball_subset_sphere ho.1)
      simpa [H, ← dist_eq_norm, heq] using hn w (hB (hAc (frontier_subset_closure hw)))
    · have hfr := hi.2
      rw [frontier_compl] at hfr
      have heq : dist w c = r := mem_sphere.mp (frontier_closedBall_subset_sphere hfr)
      have hs' : w ∈ closedBall c s := mem_closedBall.mpr (heq.le.trans (min_le_left _ _))
      have hws : u w < u c / 2 := hslt hs'
      change u w ≤ k * (Real.log ‖w-c‖ - Real.log R)
      rw [← dist_eq_norm, heq, ← neg_sub (Real.log R), mul_neg]
      change u w ≤ -(k * D)
      rw [hkD]
      linarith
  have hle := hcomp A hA (isBounded_ball.subset inter_subset_left)
    (inter_subset_left.trans (ball_subset_closedBall.trans hB)) H hCH hHH hbd x
    ⟨hx, fun h => hrx.not_ge (mem_closedBall.mp h)⟩
  apply hle.trans_lt
  exact mul_neg_of_pos_of_neg hk (sub_neg.mpr (by rw [← dist_eq_norm]; exact Real.log_lt_log hd hR))

/-- Strong maximum principle for nonpositive weak subsolutions on a connected open set. -/
theorem weak_strong_maximum {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hconn : IsPreconnected U) (hc : ContinuousOn u (closure U))
    (hs : WeakSubharmonic U u) (hn : ∀ x ∈ U, u x ≤ 0)
    (hneg : ∃ c ∈ U, u c < 0) : ∀ z ∈ U, u z < 0 := by
  let P := U ∩ u ⁻¹' Iio 0
  have hcU := hc.mono (show U ⊆ closure U from subset_closure)
  have hP : IsOpen P := isOpen_iff_mem_nhds.mpr fun x hx =>
    inter_mem (hU.mem_nhds hx.1) ((hcU.continuousAt (hU.mem_nhds hx.1)) (Iio_mem_nhds hx.2))
  obtain ⟨a, ha, ha'⟩ := hneg
  have hsub : U ⊆ P := hconn.subset_of_closure_inter_subset hP ⟨a, ha, ha, ha'⟩ (by
    intro x hx
    obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx.2)
    obtain ⟨c, hcP, hd⟩ := Metric.mem_closure_iff.mp hx.1 (R/2) (half_pos hR)
    have hB : closedBall c (R/2) ⊆ U := (closedBall_subset_closedBall'
      (by rw [dist_comm c x]; linarith : R/2 + dist c x ≤ R)).trans hball
    exact ⟨hx.2, neg_on_ball_of_neg_center hU hcU (boundedHarmonicComparison_of_weakSubharmonic hc hs)
      hn hB hcP.2 x (mem_ball.mpr hd)⟩)
  exact fun z hz => (hsub hz).2

end Muskat.Proof
