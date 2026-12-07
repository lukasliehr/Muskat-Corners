module

public import Muskat.Two.SelectorAsymptotic

@[expose] public section

/-! Tracking a continuous center with two localized height moments. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

/-- Uniform flux, size and oscillation bounds at one candidate point. -/
def SelectorBounds (W M : ℝ → ℝ) (x θ c a₀ k R : ℝ) (b : Bool) : Prop :=
  ∀ r ∈ Ioc (0:ℝ) R,
    (∀ v : ℝ, |v| ≤ θ → c*M r ≤ selectorSign b*selectorPair (deriv flankTest) W (x+r*v) r) ∧
    a₀*r^k ≤ M r ∧ (∀ d : ℝ, |d| ≤ 2*θ*r → |W (x+d)-W x| ≤ M r)

/-- The fitting tolerance is chosen from the flux tuple, before the fitted radius. -/
theorem exists_selector_tolerance {δ c θ : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hθ : 0 < θ) :
    ∃ ε > 0, 10*ε < δ ∧
      ε*(3*c*θ^2*selectorNorm vertexTest+6*selectorNorm flankTest*selectorNorm (deriv vertexTest)) <
        c*δ*θ^2 := by
  let A := 3*c*θ^2*selectorNorm vertexTest+6*selectorNorm flankTest*selectorNorm (deriv vertexTest)
  have hA : 0 ≤ A := add_nonneg (mul_nonneg (by positivity) (selectorNorm_nonneg _))
    (mul_nonneg (mul_nonneg (by norm_num) (selectorNorm_nonneg _)) (selectorNorm_nonneg _))
  let ε := min (δ/20) (c*δ*θ^2/(A+1))
  have he : 0 < ε := lt_min (by positivity) (by positivity)
  have h₁ : ε ≤ δ/20 := min_le_left ..
  have h₂ : ε*(A+1) ≤ c*δ*θ^2 := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  refine ⟨ε,he,by linarith,?_⟩
  change ε*A < c*δ*θ^2; linarith

theorem first_selector_band {f : ℝ → ℝ} {a b d : ℝ} (hab : a ≤ b) (hd : 0 < d)
    (hf : ContinuousOn f (Icc a b)) (h0 : f a = 0) :
    ∃ u ∈ Icc a b, (∀ t ∈ Icc a u, f t ≤ d) ∧ (u=b ∨ f u=d) := by
  by_cases hn : ∀ t ∈ Icc a b, f t ≤ d
  · exact ⟨b,⟨hab,le_rfl⟩,hn,Or.inl rfl⟩
  push_neg at hn
  obtain ⟨p,hp,hgt⟩ := hn
  let K := {v ∈ Icc a b | f v = d}
  have hK : IsCompact K := isCompact_Icc.of_isClosed_subset (isClosed_Icc.isClosed_eq hf continuousOn_const) inter_subset_left
  obtain ⟨w,hw,hwd⟩ := intermediate_value_Icc hp.1 (hf.mono (Icc_subset_Icc_right hp.2))
    (show d ∈ Icc (f a) (f p) from ⟨h0 ▸ hd.le,hgt.le⟩)
  obtain ⟨u,hu,hmin⟩ := hK.exists_isMinOn (show K.Nonempty from ⟨w,⟨hw.1,hw.2.trans hp.2⟩,hwd⟩) continuous_id.continuousOn
  refine ⟨u,hu.1,?_,Or.inr hu.2⟩
  intro t ht
  by_contra! h
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right (ht.2.trans hu.1.2)
  obtain ⟨v,hv,heq⟩ := intermediate_value_Icc ht.1 (hf.mono hsub) ⟨h0 ▸ hd.le,h.le⟩
  have hle : u ≤ v := hmin ⟨hsub hv,heq⟩
  have htu := le_antisymm ht.2 (hle.trans hv.2)
  rw [htu,hu.2] at h; exact h.false

theorem band_vertex_flux {W M : ℝ → ℝ} (hW : Continuous W) {ξ x θ c a₀ k R r : ℝ} {b : Bool}
    (H : SelectorBounds W M ξ θ c a₀ k R b) (hr : r ∈ Ioc (0:ℝ) R) (hθ : 0 < θ) (hx : |x-ξ| ≤ θ*r) :
    |selectorPair (deriv vertexTest) W x (θ*r)| ≤ selectorNorm (deriv vertexTest)*M r := by
  let η := deriv vertexTest
  have hη : IsTestOn univ η := deriv_test (testOn_mono vertexTest_spec (subset_univ _))
  have hZ : (∫ y, η y) = 0 := (integral_test_affine (testOn_mono vertexTest_spec (subset_univ _))).1
  have HH := selectorPair_error hη (F := fun y : ℝ => W (x+(θ*r)*y)) (G := fun _ => W ξ)
    (hW.comp (continuous_const.add (continuous_const.mul continuous_id))) continuous_const (E := M r) (by
      intro y hy
      have hh := vertexTest_spec.2.2 (tsupport_deriv_subset hy)
      let d := x-ξ+(θ*r)*y
      have hy' : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hh.1],by linarith [hh.2]⟩
      have hθr := mul_pos hθ hr.1
      have hyr : |(θ*r)*y| ≤ θ*r := by rw [abs_mul,abs_of_pos hθr]; exact mul_le_of_le_one_right hθr.le hy'
      have hd : |d| ≤ 2*θ*r := (abs_add_le ..).trans (by linarith)
      have hh := (H r hr).2.2 d hd
      rwa [show ξ+d=x+(θ*r)*y by dsimp [d]; ring] at hh)
  rw [integral_mul_const,hZ,zero_mul,sub_zero] at HH
  exact HH.trans_eq (mul_comm ..)

end Muskat.Two
