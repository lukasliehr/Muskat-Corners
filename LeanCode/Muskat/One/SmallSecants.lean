module

public import Muskat.One.DetectorLimits
public import Muskat.One.SampleAmplification
public import Muskat.One.Displacement

@[expose] public section

/-! # Uniform smallness of the graph displacement before the last contact -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem initial_pressure_subquadratic (S : OneFluid) {x₀ mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    (ht : 0 < S.releaseTime x₀) :
    Tendsto (fun r => S.p 0 (sample (apex (S.f 0) x₀) r)/r^2) (𝓝[>] 0) (𝓝 0) := by
  let c := apex (S.f 0) x₀
  let p := S.p 0
  have hp := S.pressure 0 le_rfl
  have hi := contactNecessary S hs (half_pos ht) zero_lt_one (witness_zero_before_release S (half_lt_self ht))
  have hc : Continuous (fun r => p (sample c r)) := hp.1.comp (by unfold sample; fun_prop)
  refine subquadratic_sample_of_finite hc.measurable (fun _ _ => pressure_nonneg hp _) ?_ zero_lt_one hi
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨M,hM⟩ := S.bounded
  intro r _ y _ hry
  let e : ℂ := ⟨0,y-r⟩
  have hcone : (L:ℝ)*|e.re| ≤ e.im := by simp [e,hry]
  have H := pressure_cone_antitone hL (fun x => (abs_le.mp (hM x)).2) hp e hcone (sample c y)
  have he : sample c y + e = sample c r := by apply Complex.ext <;> simp [sample,e] <;> ring
  simpa only [he] using H

/-- A finite load at t bounds the displacement of every earlier graph
by o(|x−x₀|), uniformly in time. -/
theorem small_secants_of_finite_load (S : OneFluid) {x₀ mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    (hT : 0 < S.releaseTime x₀) {F : ℂ → ℂ} (hF : IsPressureCoordinate S x₀ F) {t : ℝ}
    (ht : t ∈ Ico 0 (S.releaseTime x₀)) (hfin : loadFactor S F t ≠ ⊤) :
    ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ, |x-x₀| < δ → ∀ s ∈ Icc 0 t,
      |S.f s x-S.f 0 x| ≤ ε*|x-x₀| := by
  obtain ⟨B,hB,r₁,hr₁,hsamp⟩ := sample_amplification S hs hF
  obtain ⟨L,hL⟩ := S.lipschitz
  let c := apex (S.f 0) x₀
  let A := sample c
  let M := (loadFactor S F t).toReal
  let α := 2*(L:ℝ)+1
  let G := 16*(1+(L:ℝ)^2)
  let K := G*B*(M+1)
  have hα : 0 < α := by dsimp [α]; positivity
  have hG : 0 < G := by dsimp [G]; positivity
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  have hK : 0 < K := by dsimp [K]; positivity
  intro ε hε
  rcases ht.1.eq_or_lt with ht0 | ht0
  · subst t
    refine ⟨1,zero_lt_one,?_⟩
    intro x hx s hs'
    have h := le_antisymm hs'.2 hs'.1
    simp [h,mul_nonneg hε.le (abs_nonneg _)]
  let κ := ε^2/(K*α^2)
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hlim := initial_pressure_subquadratic S hs hT
  obtain ⟨d,hd,hd'⟩ := Metric.mem_nhdsWithin_iff.mp (hlim (Iio_mem_nhds hκ))
  refine ⟨min d r₁/α,div_pos (lt_min hd hr₁) hα,?_⟩
  intro x hx s hs'
  by_cases he : x=x₀
  · subst x
    rw [contact_before_release S hs'.1 (hs'.2.trans_lt ht.2)]
    simp
  have hr : 0 < |x-x₀| := abs_pos.mpr (sub_ne_zero.mpr he)
  let y := α*|x-x₀|
  have hy : 0 < y := mul_pos hα hr
  have hym : y < min d r₁ := by simpa only [y,mul_comm α] using (lt_div_iff₀ hα).mp hx
  have hsmall := hd' (show y ∈ ball 0 d ∩ Ioi 0 from ⟨by
    simpa [Real.dist_eq,abs_of_pos hy] using hym.trans_le (min_le_left ..),hy⟩)
  change S.p 0 (A y)/y^2 < κ at hsmall
  have hbound := (hsamp ht0 hfin y ⟨hy,(hym.trans_le (min_le_right ..)).le⟩).1.2
  rw [← witness_eq_potential S ht.1] at hbound
  let q := apex (S.f 0) x
  have hm : witness S t q ≤ witness S t (A y) := by
    let e := q-A y
    have H := hL.dist_le_mul x x₀
    simp only [Real.dist_eq] at H
    have hcone : L*|e.re| ≤ e.im := by
      change L*|(q-A y).re| ≤ (q-A y).im
      simp only [q,A,c,sample,apex,Complex.sub_re,Complex.sub_im,Complex.mul_I_re,Complex.ofReal_im,neg_zero,
        sub_zero,Complex.mul_I_im,Complex.ofReal_re]
      dsimp [y,α]; nlinarith [neg_le_abs (S.f 0 x-S.f 0 x₀)]
    simpa only [e,add_sub_cancel] using witness_cone_mono S hL ht.1 e hcone (A y)
  have H := (gap_squared_comparison S hL ht0 x).1
  change (S.f t x-S.f 0 x)^2/G ≤ witness S t q at H
  have hpos := pressure_nonneg (S.pressure 0 le_rfl) (A y)
  have H₁ : (S.f t x-S.f 0 x)^2 ≤ K*S.p 0 (A y) := by
    have hh := (div_le_iff₀ hG).mp ((H.trans hm).trans hbound)
    dsimp [K]
    change _ ≤ B*M*S.p 0 (A y)*G at hh
    nlinarith only [hh,mul_nonneg (mul_nonneg hG.le hB.le) hpos]
  have hsmall' := (div_lt_iff₀ (sq_pos_of_pos hy)).mp hsmall
  have hk : K*(κ*y^2) = (ε*|x-x₀|)^2 := by dsimp [κ,y]; field_simp [hK.ne',hα.ne']
  have H₂ := H₁.trans_lt ((mul_lt_mul_of_pos_left hsmall' hK).trans_eq hk)
  rw [abs_of_nonneg (sub_nonneg.mpr (graph_mono S le_rfl hs'.1 _))]
  exact (sub_le_sub_right (graph_mono S hs'.1 hs'.2 _) _).trans
    ((sq_le_sq₀ (sub_nonneg.mpr (graph_mono S le_rfl ht.1 _)) (mul_nonneg hε.le hr.le)).mp H₂.le)

end Muskat.Proof
