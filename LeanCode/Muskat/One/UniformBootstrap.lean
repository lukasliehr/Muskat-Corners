module

public import Muskat.One.StaticBootstrap

@[expose] public section

/-! # A pin-independent bound on the small branch of the load interval -/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
namespace Muskat.Proof

theorem uniform_scalar_bootstrap {a b d e η : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d)
    (he : 0 ≤ e) (hη : 0 < η) :
    ∃ σ > 0, ∃ M ≥ 1, σ ≤ η ∧ ∀ {K s δ : ℝ}, 0 < K → 0 ≤ s → 0 < δ → s*K ≤ σ →
      ∀ {J Θ : ℝ → ℝ}, ContinuousOn J (Icc 0 s) → ContinuousOn Θ (Icc 0 s) → J 0 = 0 → Θ 0 = 0 →
      (∀ t ∈ Icc 0 s, 0 ≤ J t) →
      (∀ t ∈ Icc 0 s, Θ t ≤ δ → (max (J t-a*t) 0)^3 ≤ K*(b*t*J t+d*J t^2+e*t^2)^2) →
      (∀ t ∈ Icc 0 s, Θ t ≤ δ → J t*K ≤ η → t*K ≤ η → Θ t ≤ δ/2) →
      J s ≤ M*s ∧ Θ s ≤ δ/2 := by
  obtain ⟨β,hβ,M,hM,H⟩ := trace_small_branch ha hb hd he
  let j := min (β/2) η
  have hj : 0 < j := lt_min (half_pos hβ) hη
  have hjβ : j < β := (min_le_left ..).trans_lt (half_lt_self hβ)
  have hM' := lt_of_lt_of_le zero_lt_one hM
  let σ := min η (j/(2*M))
  have hσ : 0 < σ := lt_min hη (div_pos hj (by positivity))
  refine ⟨σ,hσ,M,hM,min_le_left ..,?_⟩
  intro K s δ hK hs hδ hsK J Θ cJ cΘ hJ₀ hΘ₀ hJpos scalar improve
  have hts (t : ℝ) (ht : t ∈ Icc 0 s) : t*K ≤ σ := (mul_le_mul_of_nonneg_right ht.2 hK.le).trans hsK
  have good := simultaneous_first_exit (j := j/K) (div_pos hj hK) hδ cJ cΘ hJ₀ hΘ₀ (by
    intro t ht hΘ hJ
    have hsml : K*J t < β := by rw [hJ,mul_div_cancel₀ _ hK.ne']; exact hjβ
    have H' := H ht.1 (hJpos t ht) hK.le (scalar t ht hΘ) hsml
    rw [hJ,div_le_iff₀ hK] at H'
    have hbnd := (le_div_iff₀ (show 0<2*M by positivity)).mp ((hts t ht).trans (min_le_right ..))
    nlinarith only [H',hbnd,hj]) (by
    intro t ht hJ hΘ
    exact improve t ht hΘ (((le_div_iff₀ hK).mp hJ).trans (min_le_right ..)) ((hts t ht).trans (min_le_left ..)))
  obtain ⟨hJ,hΘ⟩ := good s ⟨hs,le_rfl⟩
  have hsml : K*J s < β := by
    rw [mul_comm]; exact ((lt_div_iff₀ hK).mp hJ).trans hjβ
  exact ⟨H hs (hJpos s ⟨hs,le_rfl⟩) hK.le (scalar s ⟨hs,le_rfl⟩ (hΘ.trans (half_le_self hδ.le))) hsml,hΘ⟩

end Muskat.Proof
