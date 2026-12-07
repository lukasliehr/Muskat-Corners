module

public import Muskat.Analysis.Weak

@[expose] public section

/-! # Linear operations on the weak Laplacian -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian

namespace Muskat.Proof

/-- The Laplacian of a test function is continuous and compactly supported. -/
theorem test_laplacian_regular {U : Set ℂ} {φ : ℂ → ℝ} (hφ : IsTestOn U φ) :
    Continuous (Δ φ) ∧ HasCompactSupport (Δ φ) := by
  let eval (v : ℂ) := ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℂ) ℝ ![v,v]
  have he (v : ℂ) : Continuous ((eval v) ∘ iteratedFDeriv ℝ 2 φ) :=
    (eval v).continuous.comp (hφ.1.continuous_iteratedFDeriv (by exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  have hk (v : ℂ) : HasCompactSupport ((eval v) ∘ iteratedFDeriv ℝ 2 φ) :=
    (hφ.2.1.iteratedFDeriv 2).comp_left (map_zero (eval v))
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  exact ⟨(he 1).add (he Complex.I), (hk 1).add (hk Complex.I)⟩

/-- Distributional subtraction, with local integrability ensuring ordinary
Bochner integrals split correctly. -/
theorem WeakLap.sub {U : Set ℂ} {u v f g : ℂ → ℝ} (hu : WeakLap U u f) (hv : WeakLap U v g)
    (hiu : LocallyIntegrable u) (hiv : LocallyIntegrable v)
    (hif : LocallyIntegrable f) (hig : LocallyIntegrable g) : WeakLap U (u - v) (f - g) := by
  intro φ hφ
  obtain ⟨hc, hk⟩ := test_laplacian_regular hφ
  have hl (w : ℂ → ℝ) (hw : LocallyIntegrable w) : IntegrableOn (fun z => w z * (Δ φ) z) U :=
    (hw.integrable_smul_right_of_hasCompactSupport hc hk).integrableOn
  have hr (w : ℂ → ℝ) (hw : LocallyIntegrable w) : IntegrableOn (fun z => w z * φ z) U :=
    (hw.integrable_smul_right_of_hasCompactSupport hφ.1.continuous hφ.2.1).integrableOn
  simp only [Pi.sub_apply, sub_mul, integral_sub (hl u hiu) (hl v hiv),
    integral_sub (hr f hif) (hr g hig), hu φ hφ, hv φ hφ]

theorem WeakLap.smul {U : Set ℂ} {u f : ℂ → ℝ} (hu : WeakLap U u f) (a : ℝ) :
    WeakLap U (a • u) (a • f) := by
  intro φ hφ
  simpa only [Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul] using
    congrArg (a * ·) (hu φ hφ)

end Muskat.Proof
