module

public import Muskat.One.HeightRecovery
public import Muskat.One.StaticToFlow
public import Muskat.One.PinnedFlux

@[expose] public section

/-! # The pin-independent height implication in the static bootstrap variables -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology

namespace Muskat.Proof.CornerChart

/-- The actual source used by the static certificate. -/
theorem recoverySource_eq {S : Muskat.OneFluid} {x : ℝ} (C : CornerChart (S.f 0) x) (y ρ : ℝ) :
    recoverySource C y ρ = capSource (capCompletion (C.scaledFluid y) (2*ρ))
      (capCompletion_open (C.scaledFluid_open S.lipschitz.choose_spec.continuous y) _).measurableSet := by
  simp only [recoverySource,scaledFluid,C.tip]

/-- At the fixed geometric scale of the static construction, small normalized
moment and load improve the quadratic height bound for all pins. -/
theorem height_bootstrap {S : Muskat.OneFluid} {x mL mR : ℝ} (C : CornerChart (S.f 0) x)
    (hC : IsPressureCoordinate S x C.F) (hs : InitialSides (S.f 0) x mL mR)
    {a Y₀ : ℝ} (ha : 0 < a) (ha1 : 4*a ≤ 1) (hY₀ : 0 < Y₀)
    (hsize : ∀ y ∈ Ioc 0 Y₀, ∀ z ∈ lowerCap a, ‖C.scaledMap y z‖ < (1/16:ℝ)/4) :
    ∃ B > 0, ∃ Y > 0, ∀ δ ∈ Ioc (0:ℝ) 1, ∃ η > 0,
      ∀ y ∈ Ioc 0 Y, scaleIntegral C.F (apex (S.f 0) x) (2*y) < ⊤ →
        ∀ K ≥ (1:ℝ), B*C.normalizedIntegral y ≤ K → ∀ e ∈ Ioo (0:ℝ) ((1/16:ℝ)/4), ∀ s ≥ 0,
          ∀ V : DiskObstacle e s (capSource (capCompletion (C.scaledFluid y) (2*(1/16)))
            (capCompletion_open (C.scaledFluid_open S.lipschitz.choose_spec.continuous y) _).measurableSet),
          pinHeight e (1/16) V.value ≤ δ → traceMoment (C.cutoffTrace ha y V.value)*K ≤ η → s*K ≤ η →
            pinHeight e (1/16) V.value ≤ δ/2 := by
  obtain ⟨B,hB,R,hR,hbudget⟩ := C.scaled_radial_budget hs
  obtain ⟨Y,hY,improve⟩ := pinned_height_improvement C hC hs (ρ := 1/16) (by norm_num) le_rfl ha ha1 hY₀
    (fun y hy z hz hn => hsize y hy z ⟨mem_closedBall_zero_iff.mpr hn,hz⟩)
  refine ⟨B,hB,min Y R,lt_min hY hR,fun δ hδ => ?_⟩
  obtain ⟨lam,hlam,σ,hσ,H⟩ := improve hδ.1 hδ.2
  refine ⟨min lam σ,lt_min hlam hσ,?_⟩
  intro y hy hfin K hK hk e he s hS
  rw [← C.recoverySource_eq]
  intro V hθ hJ hs'
  have hK0 := zero_lt_one.trans_le hK
  apply H ⟨hy.1,hy.2.trans (min_le_left ..)⟩ he.1 he.2 hS hK _ V
    ((le_div_iff₀ hK0).mpr (hJ.trans (min_le_left ..))) ((le_div_iff₀ hK0).mpr (hs'.trans (min_le_right ..))) hθ
  intro u hu
  have hb := hbudget hy.1 (hy.2.trans (min_le_right ..)) hfin u hu
  apply hb.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  change B*(C.rayRadius y^2/y*(scaleIntegral C.F (apex (S.f 0) x) (2*y)).toReal) ≤ K at hk
  calc
    _ = B*(C.rayRadius y^2/y*(scaleIntegral C.F (apex (S.f 0) x) (2*y)).toReal) := by ring
    _ ≤ _ := hk

end Muskat.Proof.CornerChart
