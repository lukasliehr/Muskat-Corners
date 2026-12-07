module

public import Muskat.One.ExteriorCost
public import Muskat.One.ExteriorAreaLimit
public import Muskat.One.ExteriorAreaTrace
public import Muskat.One.ExteriorIntegrable
public import Muskat.One.StripEnergy

@[expose] public section

/-! The scale-uniform exterior cost for a normalized chart of an actual flow. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate Laplacian

namespace Muskat.Proof.CornerChart

theorem exterior_cost_estimate {S : OneFluid} {x₀ mL mR : ℝ} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) (hs : InitialSides (S.f 0) x₀ mL mR) :
    ExteriorCostEstimate C S.lipschitz.choose_spec.continuous := by
  let L := S.lipschitz.choose
  have hg : LipschitzWith L (S.f 0) := S.lipschitz.choose_spec
  let K := 4*(2+2*(L:ℝ))^2
  have hK : 0 < K := by dsimp [K]; positivity
  let β := 1/(4*K+1)
  have hβ : β ∈ Ioc (0:ℝ) 1 := ⟨by dsimp [β]; positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  have hβK : 4*K^2*β^2 ≤ 1/4 := by
    have hh : 4*K*β ≤ 1 := by dsimp [β]; rw [mul_one_div,div_le_one (by positivity)]; linarith
    have hsq := (sq_le_sq₀ (mul_nonneg (by positivity) hβ.1.le) zero_le_one).mpr hh
    nlinarith only [hsq]
  obtain ⟨δ,hδ,hδ₁,a₀,ha₀,Y₀,hY₀,collar⟩ := C.reflected_collar_data_with_graph hs hg hC.2.1 hβ.1 hβ.2
  obtain ⟨A,hA,Y₁,hY₁,trace⟩ := C.exterior_area_controls_trace hC hs
  obtain ⟨Y₂,hY₂,bottom⟩ := C.exterior_bottom_flux_limit hg hs
  obtain ⟨Y₃,hY₃,intg⟩ := C.exterior_density_integrable hg hs
  let Y := min Y₀ (min Y₁ (min Y₂ Y₃))
  have hY : 0 < Y := lt_min hY₀ (lt_min hY₁ (lt_min hY₂ hY₃))
  refine ⟨δ,⟨hδ,hδ₁⟩,min a₀ (1/4),lt_min ha₀ (by norm_num),?_⟩
  intro a ha ha'
  have ha₄ : 4*a ≤ 1 := by linarith [ha'.trans (min_le_right ..)]
  obtain ⟨r,hr,T⟩ := trace ha (by linarith)
  obtain ⟨D',hD',strip⟩ := C.fixed_strip_energy hg ha hβ hβK
  refine ⟨r,hr,4*A,by positivity,D',hD',Y,hY,?_⟩
  intro y e s hy he hs₀ hs' b V H
  have hYY : y ≤ Y₀ ∧ y ≤ Y₁ ∧ y ≤ Y₂ ∧ y ≤ Y₃ := by simpa [Y,le_min_iff] using hy.2
  have he' : e ∈ Ioo (0:ℝ) (1/64) := ⟨he.1,by linarith [he.2]⟩
  let D := C.scaledChart hy.1
  let Ξ := D.reflectedMap
  let G := rescaleGraph (S.f 0) (C.F 0) (C.rayRadius y)
  have hG : LipschitzWith L G := rescale_lipschitz hg _ (C.rayRadius_positive hy.1)
  have hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ≤ 1 := (capSource_range (capCompletion (C.scaledFluid y) (2*(1/16)))
    (capCompletion_open (C.scaledFluid_open hg.continuous y) _).measurableSet).mono fun _ hz => hz.2
  obtain ⟨hsmall,hcone,hreg,hfar⟩ := collar hy.1 hYY.1 ha (ha'.trans (min_le_left ..)) he'.1 he'.2 hs' hG V H
  have hd (w : ℂ) (hw : w ∈ exteriorRect a) (hp : 0 < V.value (Ξ w)) : DifferentiableAt ℝ G (D.F (conj w)).re :=
    (hreg w hw.1 hw.2 hp).1.differentiableAt (by decide)
  have hcost := T hy.1 hYY.2.1 he' hδ₁ V hb H hfar hsmall (fun w hw h₀ => hcone w hw.1 (by rw [h₀,abs_zero,mul_zero]; exact hw.2.le))
  have hbot := bottom hy.1 ha hYY.2.2.1 ha₄ he' hδ₁ hβ.2 V hb H hsmall hcone hd
  obtain ⟨iA,iP,iX,iZ,iE,iB⟩ := intg hy.1 ha hYY.2.2.2 ha₄ he' hδ₁ hβ.2 V hb H hsmall hcone hd
  let R := 4*a
  let q := exteriorWeight ha
  let f (z : ℂ) := q z^2*(‖deriv (C.scaledMap y) (conj z)‖^2 * (gradientPair V.value V.value (Ξ z) + V.value (Ξ z)))
  let B (t : ℝ) := -(∫ x in Icc (-R) R, greenBottom Ξ V.value q t x)
  have hle (t : ℝ) (ht : t ∈ Ioc (0:ℝ) R) : (∫ z in upperRect R t, f z) ≤ 4*(B t + D'*s^2) := by
    have hinc (w : ℂ) (hw : w ∈ upperRect R t) : w ∈ exteriorRect a :=
      ⟨⟨hw.1,hw.2.1,ht.1.le.trans hw.2.2.1,hw.2.2.2⟩,ht.1.trans_le hw.2.2.1⟩
    exact strip hy.1 he' hδ₁ ht.1 ht.2 V hb H (fun w hw => hsmall w (hinc w hw).1)
      (fun w hw => hcone w (hinc w hw).1) (fun w hw => hreg w (hinc w hw).1 (hinc w hw).2)
      (iA.mono_set hinc) (iP.mono_set hinc) (iX.mono_set hinc) (iB t ht) (iZ.mono_set hinc) (iE.mono_set hinc)
  have hB : Tendsto B (𝓝[>] 0) (𝓝 (C.exteriorFlux ha y V.value)) := hbot
  have hn (z : ℂ) : 0 ≤ f z := mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (add_nonneg (gradientPair_nonneg ..) (V.bounds _).1))
  have hi : IntegrableOn f (exteriorRect a) := by
    apply (iE.add iP).congr
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) (measurableSet_exteriorRect a)] with z hz
    rcases (V.bounds (Ξ z)).1.eq_or_lt with h | hp
    · change _ + q z^2*(V.value (Ξ z)*chartJacobian Ξ z) = f z
      dsimp [f]; rw [← h]; ring
    · have hJ := D.reflected_jacobian hz.2 (hd z hz hp)
      rw [show (D.F : ℂ → ℂ) = C.scaledMap y from funext (C.scaledChart_apply hy.1)] at hJ
      change _ + q z^2*(V.value (Ξ z)*chartJacobian Ξ z) = f z
      dsimp [f]; rw [hJ]; ring
  obtain ⟨hnn,harea⟩ := C.exterior_area_of_strips (B := D') hy.1 ha V hi hB hle
  have H' := hcost.trans (mul_le_mul' le_rfl harea)
  rw [←ENNReal.ofReal_mul hA.le] at H'
  have Hreal := ENNReal.ofReal_le_ofReal_iff (show 0 ≤ A*(4*(C.exteriorFlux ha y V.value+D'*s^2)) by positivity) |>.mp H'
  exact Hreal.trans_eq (by ring)

end Muskat.Proof.CornerChart
