module

public import Muskat.Two.JacobianLimit
public import Muskat.Two.HydraulicProper

@[expose] public section

/-! # The radial winding identity for the weak hydraulic coordinates -/

set_option autoImplicit false
noncomputable section
open Classical Complex Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof Real unitInterval
open scoped ENNReal NNReal Topology ContDiff
namespace Muskat.Two

theorem radial_degree_of_weak_gradient {u v : ℂ → ℝ} {D E : ℂ → ℂ}
    (cu : Continuous u) (cv : Continuous v) (hu : WeakSpatialGradient u D) (hv : WeakSpatialGradient v E) :
    let F (z : ℂ) := (⟨u z,v z⟩ : ℂ)
    RadialDegreeLaw F (Complex.equivRealProdCLM.symm.continuous.comp (cu.prodMk cv))
      (fun z => (D z).re*(E z).im-(D z).im*(E z).re) := by
  intro F c R hR q ρ hρ h ch h0 hoff hsep
  let K := closedBall c R
  let U := sphere c R
  let f (n : ℕ) (z : ℂ) : ℂ := ⟨smoothed u n z,smoothed v n z⟩
  have hc : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp (cu.prodMk cv)
  have hc₁ (n : ℕ) := smoothed_smooth cu.locallyIntegrable n
  have hc₂ (n : ℕ) := smoothed_smooth cv.locallyIntegrable n
  have cFn (n : ℕ) : Continuous (f n) := Complex.equivRealProdCLM.symm.continuous.comp
    ((hc₁ n).continuous.prodMk (hc₂ n).continuous)
  have hlim : TendstoLocallyUniformly f F atTop := by
    apply tendstoLocallyUniformly_iff_forall_tendsto.mpr
    intro z
    have H : Tendsto (fun p : ℕ × ℂ => f p.1 p.2) (atTop ×ˢ 𝓝 z) (𝓝 (F z)) :=
      Complex.equivRealProdCLM.symm.continuous.continuousAt.tendsto.comp
        ((smoothed_joint cu z).prodMk_nhds (smoothed_joint cv z))
    exact (((hc.tendsto z).comp tendsto_snd).prodMk_nhds H).mono_right (nhds_le_uniformity _)
  let k (n : ℕ) (z : ℂ) := h (‖f n z-q‖^2)
  let k₀ (z : ℂ) := h (‖F z-q‖^2)
  have hk (n : ℕ) : Continuous (k n) := ch.continuous.comp (((cFn n).sub continuous_const).norm.pow 2)
  have hk₀ : Continuous k₀ := ch.continuous.comp ((hc.sub continuous_const).norm.pow 2)
  have hp (z : ℂ) : Tendsto (fun n => k n z) atTop (𝓝 (k₀ z)) := ch.continuous.continuousAt.tendsto.comp
    ((((tendstoLocallyUniformlyOn_univ.mpr hlim).tendsto_at (mem_univ z)).sub_const q).norm.pow 2)
  obtain ⟨B,hB⟩ := (isCompact_Icc (a := 0) (b := ρ^2)).exists_bound_of_continuousOn ch.continuous.continuousOn
  have hb₀ : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl,sq_nonneg _⟩)
  have hb (t : ℝ) (ht : 0 ≤ t) : |h t| ≤ B := by
    rcases le_or_gt t (ρ^2) with hi | hi
    · exact hB t ⟨ht,hi⟩
    · simpa only [hoff t hi.le,abs_zero] using hb₀
  have component {G : ℂ → ℂ} {w : ℂ → ℝ} (H : WeakSpatialGradient w G) (l : ℂ →L[ℝ] ℝ) :
      SquareLimit (volume.restrict K) (smoothed (fun z => l (G z))) (fun z => l (G z)) :=
    mollifier_SquareLimit (fun A hA => (H.1 A hA).2.continuousLinearMap_comp l) (isCompact_closedBall _ _)
  have H := weighted_jacobian_limit (component hu Complex.reCLM) (component hu Complex.imCLM)
    (component hv Complex.reCLM) (component hv Complex.imCLM) (fun n => (hk n).measurable)
    hk₀.measurable hb₀ (fun n z => hb _ (sq_nonneg _)) (fun z => hb _ (sq_nonneg _)) hp
  let M (n : ℕ) := ∫ z in K, k n z * mapJacobian (smoothed u n) (smoothed v n) z
  have lim : Tendsto M atTop (𝓝 (∫ z in K,k₀ z*((D z).re*(E z).im-(D z).im*(E z).re))) := by
    apply H.congr
    intro n
    unfold M mapJacobian
    rw [(hu.mollified_partials n).1,(hu.mollified_partials n).2,(hv.mollified_partials n).1,(hv.mollified_partials n).2]
    rfl
  have hU : IsCompact U := isCompact_sphere _ _
  have hUn : U.Nonempty := ⟨circleMap c R 0,circleMap_mem_sphere _ hR.le _⟩
  obtain ⟨z,hz,hmin⟩ := hU.exists_isMinOn hUn ((hc.sub continuous_const).norm.continuousOn)
  let ε := (‖F z-q‖-ρ)/2
  have hε : 0 < ε := half_pos (sub_pos.mpr (hsep z hz))
  have HU := (tendstoLocallyUniformly_iff_forall_isCompact.mp hlim U hU)
  have eq : ∀ᶠ n in atTop, M n =
      (windingNumber (diskBoundaryCurve F hc c R) q:ℝ)*(∫ z : ℂ, h (‖z‖^2)) := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp HU ε hε] with n hn
    have Hdist (x : ℂ) (hx : x ∈ U) : ‖f n x-F x‖ < ε := by
      simpa only [dist_eq_norm,norm_sub_rev (f n x)] using hn x hx
    have min (x : ℂ) (hx : x ∈ U) : ‖F z-q‖ ≤ ‖F x-q‖ := isMinOn_iff.mp hmin _ hx
    have Hsep (x : ℂ) (hx : x ∈ U) : ρ < ‖f n x-q‖ := by
      have hh := norm_sub_le_norm_sub_add_norm_sub (F x) (f n x) q
      rw [norm_sub_rev (F x) (f n x)] at hh
      have h := Hdist x hx; dsimp [ε] at h; linarith [min x hx,hsep z hz]
    have close (t : I) := Hdist _ (circleMap_mem_sphere c hR.le (2*π*(t:ℝ)-π))
    have endp (F : ℂ → ℂ) (hc : Continuous F) : diskBoundaryCurve F hc c R 0 = diskBoundaryCurve F hc c R 1 := by
      apply congrArg F
      simp [circleMap,Complex.exp_mul_I,show 2*π-π = π by ring]
    have wind := windingNumber_eq_of_dist_lt (q := q) (endp F hc) (endp (f n) (cFn n)) (fun t => by
      apply (close t).trans
      have H := min _ (circleMap_mem_sphere c hR.le (2*π*(t:ℝ)-π))
      change ε < ‖F _-q‖
      dsimp [ε]; linarith [hsep z hz])
    have mass := smooth_radial_degree ((hc₁ n).of_le (by decide)) ((hc₂ n).of_le (by decide))
      c R hR q ρ hρ h ch h0 hoff Hsep
    change M n = (windingNumber (diskBoundaryCurve (f n) (cFn n) c R) q : ℝ) * _ at mass
    rw [← wind] at mass; exact mass
  exact tendsto_nhds_unique_of_eventuallyEq lim tendsto_const_nhds eq

theorem hydraulic_radial_degree {J : Set ℝ} {S : TwoFluid J} {t : J} (H : HydraulicState S t) :
    RadialDegreeLaw H.point H.point_continuous (fun z => viscosityAt S t z*‖hydraulicGradient S t z‖^2) := by
  have h := radial_degree_of_weak_gradient H.stream_cont H.conjugate_cont H.stream_gradient H.conjugate_gradient
  have he (z : ℂ) :
      (hydraulicGradient S t z).re*((conjugateGradient (viscosityAt S t) (hydraulicGradient S t)) z).im-
      (hydraulicGradient S t z).im*((conjugateGradient (viscosityAt S t) (hydraulicGradient S t)) z).re =
      viscosityAt S t z*‖hydraulicGradient S t z‖^2 := by
    simp [conjugateGradient,Complex.mul_re,Complex.mul_im,Complex.real_smul,Complex.sq_norm,Complex.normSq_apply]; ring
  unfold HydraulicState.point
  simpa only [funext he] using h

end Muskat.Two
