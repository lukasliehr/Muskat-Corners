module

public import Muskat.One.PinnedCost
public import Muskat.One.StaticToFlow

@[expose] public section

/-! # The pin-independent scalar inequality for the trace moment -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- Combine the actual upper flux, the core cost and Hölder with the
registered exterior lower bound. None of the scalar coefficients depends
on the pin, the load, or the choice of normalized physical scale. -/
theorem scalar_trace_of_exterior {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) (hbij : BijOn C.F {z : ℂ | z.im < 0} (below g))
    {a r B D : ℝ} (ha : 0 < a) (ha' : 4*a ≤ 1) (hr : 0 < r) (hra : r ≤ a)
    (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ b₀ ≥ 0, ∃ d₀ ≥ 0, ∃ e₀ ≥ 0, ∃ W > 0, ∃ Y > 0,
    ∀ {y e s k : ℝ}, 0 < y → y ≤ Y → 0 < e → e < (1/16:ℝ)/4 → 0 ≤ s → 0 < k → k ≤ 1 →
      scaleIntegral C.F (apex g x₀) (2*y) < ⊤ → (∀ z ∈ lowerCap a, ‖C.scaledMap y z‖ < (1/16:ℝ)/4) →
      let b := capSource (capCompletion (C.scaledFluid y) (2*(1/16)))
        (capCompletion_open (C.scaledFluid_open hg.continuous y) _).measurableSet
      ∀ V : DiskObstacle e s b,
      (∀ z : ℂ, e < ‖z‖ → ‖z‖ < 1/16 → V.value z ≤ k^2*‖z‖^2) →
      let h (u : ℝ) := V.value (C.scaledMap y (u:ℂ))
      let J := traceMoment (C.cutoffTrace ha y V.value)
      innerTraceCost h (fun u => ‖C.scaledEdge y u‖) r ≤ B*(C.exteriorFlux ha y V.value + D*s^2) →
      (max (J-(6*a/r^2)*s) 0)^3 ≤ W*C.normalizedIntegral y * (b₀*s*J+d₀*J^2+e₀*s^2)^2 := by
  obtain ⟨P,hP,Q,hQ,upper⟩ := C.pinned_flux_upper ha hg hbij
  obtain ⟨Y₁,hY₁,lip⟩ := C.pinned_trace_lipschitz hg.continuous hs
  obtain ⟨Y₂,hY₂,integ⟩ := C.pinned_inner_integrable hg hs
  obtain ⟨W,hW,Y₃,hY₃,weights⟩ := C.scaledWeight_control hg hs
  refine ⟨B*P,mul_nonneg hB hP,B/(2*π),div_nonneg hB (by positivity),B*(Q+D),mul_nonneg hB (add_nonneg hQ hD),
    W,hW,min Y₁ (min Y₂ Y₃),lt_min hY₁ (lt_min hY₂ hY₃),?_⟩
  intro y e s k hy hyY he he' hs' hk hk' hI hsize b V hθ h J hlower
  have he₁ : e ≤ 1/2 := by linarith
  have hr₁ : r ≤ 1 := by linarith
  have cb := capSource_range (capCompletion (C.scaledFluid y) (2*(1/16))) (capCompletion_open (C.scaledFluid_open hg.continuous y) _).measurableSet
  have SS := C.scaledMap_continuous y
  let G (u : ℝ) := C.scaledMap y (u:ℂ)
  have cG : Continuous G := SS.comp Complex.continuous_ofReal
  have hG₀ : G 0 = 0 := by simp [G,scaledMap]
  have hi := pinTrace_integrable he he₁ ha V cG hG₀
  obtain ⟨hi₁,hi₂⟩ := integ hy ((mul_le_of_le_one_right hy.le hr₁).trans (hyY.trans ((min_le_right ..).trans (min_le_left ..))))
    he he₁ V (a := r)
  have hWgt := weights hy (hyY.trans ((min_le_right ..).trans (min_le_right ..))) hr hr₁
  have hWgt' := hWgt.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI)
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI.ne) hWgt
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (mul_nonneg hW.le (div_nonneg (sq_nonneg _) hy.le))] at hreal
  change _ ≤ W*(C.rayRadius y^2/y)*(scaleIntegral C.F (apex g x₀) (2*y)).toReal at hreal
  have hK : (C.scaledReciprocalWeight y r).toReal ≤ W*C.normalizedIntegral y := hreal.trans_eq (mul_assoc ..)
  have hu := upper hy he he₁ hs' (capCompletion_open (C.scaledFluid_open hg.continuous y) (2*(1/16))) (subset_capCompletion _ _) V (fun _ hz => (hsize _ hz).trans (by norm_num))
    (lip hy ((mul_le_of_le_one_right hy.le ha').trans (hyY.trans (min_le_left ..))) he (by norm_num)
      (by norm_num) he' hk hk' hsize V (cb.mono fun _ hx => hx.2) hθ)
  change C.exteriorFlux ha y V.value ≤ P*s*J + Q*s^2+J^2/(2*π) at hu
  let cost := innerTraceCost h (fun u => ‖C.scaledEdge y u‖) r
  let Jin := ∫ u in traceCore r, h u/u^2
  have hc : Continuous h := V.continuous.comp cG
  have hnon (u : ℝ) : 0 ≤ h u := (V.bounds _).1
  have hhold := inner_trace_holder hc.measurable (C.scaledEdge_measurable y).norm hnon (fun _ => norm_nonneg _)
    hi₁ hi₂ hWgt'
  change Jin^3 ≤ cost^2*(C.scaledReciprocalWeight y r).toReal at hhold
  have hJin : 0 ≤ Jin := integral_nonneg (fun _ => div_nonneg (hnon _) (sq_nonneg _))
  have hcost : 0 ≤ cost := integral_nonneg (fun _ => div_nonneg
    (mul_nonneg (rpow_nonneg (hnon _) _) (norm_nonneg _)) (sq_nonneg _))
  have hb₀ := moment_core_error ha hr hs' (fun u => V.bounds (G u)) hi hi₁
  change J ≤ Jin+(6*a/r^2)*s at hb₀
  have hpow : (max (J-(6*a/r^2)*s) 0)^3 ≤ Jin^3 :=
    pow_le_pow_left₀ (le_max_right ..) (max_le (by linarith) hJin) 3
  let H := B*P*s*J + B/(2*π)*J^2 + B*(Q+D)*s^2
  have HH : cost ≤ H := by
    change cost ≤ B*(C.exteriorFlux ha y V.value+D*s^2) at hlower
    dsimp [H]
    nlinarith only [hlower,mul_le_mul_of_nonneg_left hu hB,
      show B*(J^2/(2*π)) = B/(2*π)*J^2 by ring]
  exact hpow.trans (hhold.trans ((mul_le_mul ((sq_le_sq₀ hcost (hcost.trans HH)).mpr HH) hK
    ENNReal.toReal_nonneg (sq_nonneg _)).trans_eq (mul_comm ..)))

end Muskat.Proof.CornerChart
