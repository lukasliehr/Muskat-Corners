module

public import Muskat.Analysis.CompactFields

@[expose] public section

/-! # Locally uniform recovery from almost-everywhere convergence -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped Topology NNReal
namespace Muskat.Proof

/-- A locally uniform Cauchy estimate gives locally uniform convergence
to the pointwise limit in any complete metric range. -/
theorem local_uniform_of_local_cauchy {E : Type*} [MetricSpace E] [CompleteSpace E] [Nonempty E]
    {f : ℕ → ℂ → E} {U : Set ℂ}
    (H : ∀ x ∈ U, ∀ ε > 0, ∃ δ > 0, ball x δ ⊆ U ∧
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ ball x δ, dist (f m y) (f n y) < ε) :
    TendstoLocallyUniformlyOn f (fun x => atTop.limUnder (fun n => f n x)) atTop U := by
  let v (z : ℂ) := atTop.limUnder (fun n => f n z)
  change TendstoLocallyUniformlyOn f v atTop U
  have hpt (x : ℂ) (hx : x ∈ U) : Tendsto (fun n => f n x) atTop (𝓝 (v x)) := by
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete (u := fun n => f n x) (Metric.cauchySeq_iff.mpr (by
      intro ε hε
      obtain ⟨δ,hδ,_,N,hN⟩ := H x hx ε hε
      exact ⟨N,fun m hm n hn => hN m hm n hn x (mem_ball_self hδ)⟩))
    simpa only [v,ha.limUnder_eq] using ha
  apply Metric.tendstoLocallyUniformlyOn_iff.mpr
  intro ε hε x hx
  obtain ⟨δ,hδ,hu,N,hN⟩ := H x hx (ε/2) (half_pos hε)
  refine ⟨ball x δ,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hδ),?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  intro y hy
  have ht := (hpt y (hu hy)).dist (tendsto_const_nhds (x := f n y))
  exact lt_of_le_of_lt (le_of_tendsto ht ((eventually_ge_atTop N).mono
    fun m hm => (hN m hm n hn y hy).le)) (half_lt_self hε)

/-- Uniform local Lipschitz bounds on the tail of a sequence upgrade its
almost-everywhere limit to a locally uniform continuous representative. -/
theorem local_uniform_of_ae {f : ℕ → ℂ → ℝ} {u : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hae : ∀ᵐ z ∂volume, Tendsto (fun n => f n z) atTop (𝓝 (u z)))
    (hl : ∀ z ∈ U, ∃ r > 0, ∃ K : ℝ≥0, ∀ᶠ n in atTop, LipschitzOnWith K (f n) (ball z r)) :
    ∃ v : ℂ → ℝ, v =ᵐ[volume] u ∧ TendstoLocallyUniformlyOn f v atTop U := by
  let v (z : ℂ) := atTop.limUnder (fun n => f n z)
  have he : v =ᵐ[volume] u := hae.mono fun _ hz => hz.limUnder_eq
  have H (x : ℂ) (hx : x ∈ U) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ball x δ ⊆ U ∧ ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ y ∈ ball x δ,
        dist (f m y) (f n y) < ε := by
    obtain ⟨r,hr,K,hK⟩ := hl x hx
    obtain ⟨t,ht,htx⟩ := Metric.isOpen_iff.mp hU x hx
    let δ := min (min t r) (ε/(8*(K+1)))
    have hd : 0 < δ := lt_min (lt_min ht hr) (by positivity)
    have hdt : δ ≤ t := (min_le_left ..).trans (min_le_left ..)
    have hdr : δ ≤ r := (min_le_left ..).trans (min_le_right ..)
    have hδ : δ*(8*((K:ℝ)+1)) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    obtain ⟨z,hz,hgood⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
      ((isOpen_ball.measure_pos (volume : Measure ℂ) (nonempty_ball.mpr hd)).ne') (ae_restrict_of_ae hae)
    have hz' : z ∈ ball x r := ball_subset_ball hdr hz
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hK.and ((Metric.tendsto_nhds.mp hgood (ε/8)) (by positivity)))
    refine ⟨δ,hd,(ball_subset_ball hdt).trans htx,N,?_⟩
    intro m hm n hn y hy
    have hy' := ball_subset_ball hdr hy
    have hdist : dist y z ≤ 2*δ := by
      have hh := dist_triangle y x z
      rw [dist_comm x z] at hh
      linarith [mem_ball.mp hy,mem_ball.mp hz]
    have bound (j : ℕ) (hj : N ≤ j) : dist (f j y) (f j z) ≤ 2*(K:ℝ)*δ :=
      ((hN j hj).1.dist_le_mul y hy' z hz').trans
        ((mul_le_mul_of_nonneg_left hdist K.coe_nonneg).trans_eq (by ring))
    have h₂ := dist_triangle (f m y) (f m z) (f n y)
    have h₃ := dist_triangle (f m z) (u z) (f n y)
    have h₄ := dist_triangle (u z) (f n z) (f n y)
    rw [dist_comm (u z) (f n z),dist_comm (f n z) (f n y)] at h₄
    linarith [(hN m hm).2,(hN n hn).2,bound m hm,bound n hn]
  exact ⟨v,he,local_uniform_of_local_cauchy H⟩

end Muskat.Proof
