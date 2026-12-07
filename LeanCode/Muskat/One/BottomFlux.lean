module

public import Muskat.One.ReflectedNormal
public import Muskat.One.ReflectedCompact
public import Muskat.One.BlowupData

@[expose] public section

/-! The lower edge limit of the physical cofactor flux in the exterior chart. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem fluxY_reflected_bound {L : ℝ≥0} (hg : LipschitzWith L g) {w : ℂ} (ht : 0 < w.im)
    (hd : DifferentiableAt ℝ g (C.F (conj w)).re) (V : ℂ → ℝ) :
    ‖fluxY C.reflectedMap V w‖ ≤ ‖fderiv ℝ V (C.reflectedMap w)‖*((2+2*(L:ℝ))*‖deriv C.F (conj w)‖) := by
  apply ((fderiv ℝ V (C.reflectedMap w)).le_opNorm _).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [norm_mul,Complex.norm_I,one_mul,(C.reflected_frame ht hd).1]
  have hm := norm_deriv_le_of_lipschitz hg (x₀ := (C.F (conj w)).re)
  rw [Real.norm_eq_abs] at hm
  exact (reflectionLinear_bound _ _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

/-- The parameter boundary integral of the unclipped cofactor converges to the
signed physical normal paired with the chart trace, including vanishing pin edges. -/
theorem exterior_bottom_flux_limit {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) :
    ∃ Y > 0, ∀ {y a e s δ β : ℝ} (hy : 0 < y) (ha : 0 < a), y ≤ Y → 4*a ≤ 1 →
      e ∈ Ioo (0:ℝ) (1/64) → δ ≤ 1 → β ≤ 1 →
      ∀ {b : RealField} (V : DiskObstacle e s b), (∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1) →
      (∀ z, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ δ*‖z‖^2) →
      let D := C.scaledChart hy
      let Ξ := D.reflectedMap
      let G := rescaleGraph g (C.F 0) (C.rayRadius y)
      (∀ w ∈ upperRect (4*a) 0, ‖Ξ w‖ < 1/64) →
      (∀ w ∈ upperRect (4*a) 0, β*|w.re| ≤ w.im → V.value (Ξ w) = 0) →
      (∀ w ∈ exteriorRect a, 0 < V.value (Ξ w) → DifferentiableAt ℝ G (D.F (conj w)).re) →
      Tendsto (fun t : ℝ => -(∫ x in Icc (-(4*a)) (4*a), exteriorWeight ha (⟨x,t⟩ : ℂ)^2 *
        V.value (Ξ ⟨x,t⟩) * fluxY Ξ V.value ⟨x,t⟩)) (𝓝[>] 0) (𝓝 (C.exteriorFlux ha y V.value)) := by
  obtain ⟨r₁,hr₁,HS⟩ := C.scaled_compact_stretch hg.continuous hs
  obtain ⟨r₂,hr₂,Hfl⟩ := C.rescaled_flanks hs
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro y a e s δ β hy ha hY ha' he hδ hβ b V hb H D Ξ G hsmall hcone hdiff
  let R := 4*a
  have hR : 0 < R := by dsimp [R]; positivity
  let J := Icc (-R) R
  let P (u : ℝ) := C.scaledMap y (u:ℂ)
  have he' : e ≤ 1/2 := by linarith [he.2]
  have hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy)
  have cΞ : Continuous Ξ := D.reflectedMap_continuous hG.continuous
  have heq (u : ℝ) : Ξ (u:ℂ) = P u := (D.reflectedMap_on_real u).trans (C.scaledChart_apply hy _)
  have hD (z : ℂ) : D.F z = C.scaledMap y z := C.scaledChart_apply hy z
  obtain ⟨d,hd,hstrip⟩ := C.reflected_central_strip hy he.1 he' hG.continuous V hβ hcone
  obtain ⟨M,hM,Hstretch⟩ := HS hy ((mul_le_of_le_one_right hy.le ha').trans (hY.trans (min_le_left ..))) hd
  have hPV := pin_gradient_bound he.1 (by norm_num : (0:ℝ) < 1/16) (by norm_num) (by linarith [he.2])
    zero_lt_one le_rfl V hb (fun z hz hρ => (H z hz hρ).trans
      (by nlinarith [mul_le_mul_of_nonneg_right hδ (sq_nonneg ‖z‖)]))
  let N := 640*((2+2*(L:ℝ))*M)
  have hN : 0 ≤ N := by dsimp [N]; positivity
  have hflux (w : ℂ) (hw : w ∈ exteriorRect a) : ‖fluxY Ξ V.value w‖ ≤ N := by
    rcases (V.bounds (Ξ w)).1.eq_or_lt with hz | hp
    · have hmin : IsLocalMin V.value (Ξ w) := Eventually.of_forall (fun p => hz ▸ (V.bounds p).1)
      simp [fluxY,hmin.fderiv_eq_zero,hN]
    have hn := hsmall w hw.1
    have hpin : e < ‖Ξ w‖ := by
      by_contra! h
      have hh := V.boundary _ (fun h' => h.not_gt h'.1)
      rw [capLift_inner s (h.trans he')] at hh
      exact hp.ne' hh
    have h₁ := hPV (Ξ w) hpin (by linarith)
    have h₂ := Hstretch hw.1 (hstrip w hw.1 hp) hw.2
    have h₃ := D.fluxY_reflected_bound hG hw.2 (hdiff w hw hp) V.value
    rw [show (D.F : ℂ → ℂ) = C.scaledMap y from funext hD] at h₃
    exact h₃.trans (mul_le_mul (by linarith : ‖fderiv ℝ V.value (Ξ w)‖ ≤ 640)
      (mul_le_mul_of_nonneg_left h₂ (by positivity)) (by positivity) (by norm_num))
  let z (x t : ℝ) : ℂ := ⟨x,t⟩
  let q (x : ℝ) := traceCutoff a ha x/x
  let U (t x : ℝ) := -(q x^2*V.value (Ξ (z x t))*fluxY Ξ V.value (z x t))
  let B (x : ℝ) := C.inwardFlux y V.value x*(traceCutoff a ha x*(C.cutoffTrace ha y V.value x/x^2))
  have hu (t : ℝ) : Measurable (U t) := by
    have hz : Measurable (fun x : ℝ => z x t) := (Complex.equivRealProdCLM.symm.continuous.comp
      (continuous_id.prodMk continuous_const)).measurable
    exact ((((traceCutoff a ha).continuous.measurable.div measurable_id).pow_const 2).mul
      ((V.continuous.measurable.comp cΞ.measurable).comp hz) |>.mul ((fluxY_measurable cΞ.measurable V.value).comp hz)).neg
  have hs₀ : 0 ≤ s := (V.bounds 0).1.trans (V.bounds 0).2
  have hJ (x t : ℝ) (hx : x ∈ J) (ht : 0 < t) (htR : t ≤ R) : z x t ∈ exteriorRect a :=
    ⟨⟨hx.1,hx.2,ht.le,htR⟩,ht⟩
  have htR : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioc 0 R := Ioc_mem_nhdsGT hR
  have hbound : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ᵐ x ∂volume.restrict J, ‖U t x‖ ≤ (1/d)^2*s*N := by
    filter_upwards [htR] with t ht
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with x hx
    have hw := hJ x t hx ht.1 ht.2
    rcases (V.bounds (Ξ (z x t))).1.eq_or_lt with hz | hp
    · simp only [U,hz.symm,mul_zero,zero_mul,neg_zero,norm_zero]; positivity
    have hx' : d ≤ |x| := hstrip _ hw.1 hp
    have hq : |q x| ≤ 1/d := by
      change |traceCutoff a ha x/x| ≤ 1/d
      rw [abs_div,abs_of_nonneg (traceCutoff a ha).nonneg]
      exact div_le_div₀ zero_le_one (traceCutoff a ha).le_one hd hx'
    have hq₂ := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0≤1/d)).mpr hq
    simpa only [U,norm_neg,norm_mul,Real.norm_eq_abs,abs_sq,sq_abs,abs_of_pos hp] using
      (mul_le_mul (mul_le_mul hq₂ (V.bounds _).2 hp.le (sq_nonneg _))
        (hflux _ hw) (norm_nonneg _) (mul_nonneg (sq_nonneg _) hs₀))
  have hlim : ∀ᵐ x ∂volume.restrict J, Tendsto (fun t : ℝ => U t x) (𝓝[>] 0) (𝓝 (B x)) := by
    filter_upwards [ae_restrict_of_ae (C.scaledEdge_ae hg hy),self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with x hdX hx
    have hzt : Tendsto (z x) (𝓝[>] 0) (𝓝 (x:ℂ)) :=
      (show Continuous (z x) from Complex.equivRealProdCLM.symm.continuous.comp (continuous_const.prodMk continuous_id)).continuousAt.continuousWithinAt
    have htV : Tendsto (fun t : ℝ => V.value (Ξ (z x t))) (𝓝[>] 0) (𝓝 (V.value (P x))) := by
      simpa only [Function.comp_def,heq] using (V.continuous.comp cΞ).continuousAt.tendsto.comp hzt
    let Vx := V.value (P x)
    have hid : B x = -(q x^2*Vx*(fderiv ℝ V.value (P x) (Complex.I*C.scaledEdge y x))) := by
      dsimp [B,q,Vx,cutoffTrace,inwardFlux,P]; ring
    rw [hid]
    have Hlim : Tendsto (fun t : ℝ => V.value (Ξ (z x t))*fluxY Ξ V.value (z x t)) (𝓝[>] 0)
        (𝓝 (Vx*fderiv ℝ V.value (P x) (Complex.I*C.scaledEdge y x))) := by
      rcases (V.bounds (P x)).1.eq_or_lt with hz | hp
      · change 0 = Vx at hz
        rw [←hz,zero_mul]
        have hvt : Tendsto (fun t : ℝ => V.value (Ξ (z x t))) (𝓝[>] 0) (𝓝 0) := by change Tendsto _ _ (𝓝 Vx) at htV; rwa [←hz] at htV
        apply hvt.zero_mul_isBoundedUnder_le
        apply isBoundedUnder_of_eventually_le (a := N)
        filter_upwards [htR] with t ht; exact hflux _ (hJ x t hx ht.1 ht.2)
      have hrect : (x:ℂ) ∈ upperRect R 0 := ⟨hx.1,hx.2,le_rfl,hR.le⟩
      have hpn := hsmall (x:ℂ) hrect
      rw [heq] at hpn
      have hx0 : x ≠ 0 := by
        intro hx₀
        have h₀ : β*|(x:ℂ).re| ≤ (x:ℂ).im := by simp [hx₀]
        exact hp.ne' ((heq x) ▸ hcone _ hrect h₀)
      have h0re : (D.F (0:ℝ)).re = 0 := by simp [hD,scaledMap]
      have hpre : (D.F (x:ℂ)).re ≠ 0 := fun h =>
        hx0 (D.boundary_strictMono.injective (h.trans h0re.symm))
      have hfl := Hfl hy (hY.trans (min_le_right ..)) hpre (by
        have h := Complex.abs_re_le_norm (D.F (x:ℂ)); rw [hD] at h ⊢; dsimp [P] at hpn; linarith)
      have hpin : e < ‖P x‖ := by
        by_contra! h
        have H' := V.boundary _ (fun h' => h.not_gt h'.1)
        rw [capLift_inner s (h.trans he')] at H'
        exact hp.ne' H'
      have hmem : P x ∈ pinDomain e := ⟨hpin,by linarith⟩
      have hreg : ContDiffAt ℝ 1 V.value (P x) := V.regular.contDiffAt ((pinDomain e).isOpen.mem_nhds hmem)
      have hd' : HasDerivAt (fun u : ℝ => D.F (u:ℂ)) (C.scaledEdge y x) x := by simpa only [hD] using hdX
      have hr' : ContDiffAt ℝ 1 V.value (D.F (x:ℂ)) := (hD _) ▸ hreg
      have hfluxlim := D.reflected_normal_at hd' (hfl.of_le (show (1:ℕ∞ω) ≤ (∞:ℕ∞ω) by decide)) hG.continuous hr'
      simpa only [hD] using htV.mul hfluxlim
    simpa only [U,mul_assoc] using (Hlim.const_mul (q x^2)).neg
  have Hlim := tendsto_integral_filter_of_dominated_convergence (μ := volume.restrict J)
    (fun _ => (1/d)^2*s*N) (Eventually.of_forall (fun t => (hu t).aestronglyMeasurable)) hbound
    (integrableOn_const (isCompact_Icc.measure_ne_top (μ := (volume : Measure ℝ)))) hlim
  have hB : (∫ x in J, B x) = C.exteriorFlux ha y V.value := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have h₀ : 3*a ≤ |x| := by
      by_contra! h
      exact hx (show -(4*a) ≤ x ∧ x ≤ 4*a from ⟨by linarith [(abs_lt.mp h).1],by linarith [(abs_lt.mp h).2]⟩)
    simp [B,traceCutoff_zero ha h₀]
  rw [hB] at Hlim
  simpa only [U,integral_neg,J,R,q,z,exteriorWeight] using Hlim

end Muskat.Proof.CornerChart
