module

public import Muskat.Two.ReflectCone
public import Muskat.Two.SignedMode
public import Muskat.Two.GraphModeProfile
public import Muskat.Two.SelectorMeagre

@[expose] public section

/-! The selected trace profile and meagerness for all true unequal-viscosity corners. -/

noncomputable section

open Set Metric Filter
open scoped Topology

namespace Muskat.Two

theorem selectedTraceProfile_of_mixed {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper)
    (t : I) (x q : ℝ) (hsec : Tendsto (fun r => (S.f t (x+r)-S.f t x)/r) (𝓝[>] 0) (𝓝 q))
    (mixed : ∃ P : CornerModePair (⟨1,q⟩ : ℂ), P.MixedLimits (hydraulicCoordinate S hμ t) (apex (S.f t) x)) :
    SelectedTraceProfile S hμ t x := by
  obtain ⟨P,hP⟩ := mixed
  have home := hydraulicHomeomorph hμ (hydraulicState S hμ t)
  have hc : Continuous (hydraulicCoordinate S hμ t) := home.continuous
  have hp (r : ℝ) (hr : 0 < r) := coordinateAmplitude_pos hc home.bijective.1 (apex (S.f t) x) hr
  rcases P.select_pure hp hP with h|h
  · obtain ⟨γ,hγ,HC⟩ := signed_limit_of_pure hc P.low_cont P.low_ray hp h
    exact selectedTraceProfile_of_mode S hμ t x q P.lowDegree γ P.low P.low_cont ⟨P.low_pos,P.low_lt_one.trans (by norm_num)⟩
      P.low_lt_one.ne hγ P.low_scale P.low_ray hsec hp HC
  · obtain ⟨γ,hγ,HC⟩ := signed_limit_of_pure hc P.high_cont P.high_ray hp h
    exact selectedTraceProfile_of_mode S hμ t x q P.highDegree γ P.high P.high_cont
      ⟨zero_lt_one.trans P.one_lt_high,P.high_lt_two⟩ P.one_lt_high.ne' hγ P.high_scale P.high_ray hsec hp HC

theorem corner_selected_trace_profile {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper)
    (t : I) (x : ℝ) (hc : IsCorner (S.f t) x) : SelectedTraceProfile S hμ t x := by
  obtain ⟨p,q,hpq,hl,hr⟩ := hc
  exact selectedTraceProfile_of_mixed S hμ t x q hr (cornerMixedLimits S hμ hpq hl hr)

/-- The time projection of all unequal-viscosity finite-secant corners is meagre
in the closed interval, including its relative endpoints. -/
theorem unequal_corner_times_meagre {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b))
    (hμ : S.μLower ≠ S.μUpper) :
    IsMeagre (Prod.fst '' {z : Icc a b × ℝ | IsCorner (S.f z.1) z.2}) := by
  apply (selected_corner_times_meagre hab S hμ).mono
  apply image_mono
  intro z hz
  exact ⟨hz,corner_selected_trace_profile S hμ z.1 z.2 hz⟩

end Muskat.Two
