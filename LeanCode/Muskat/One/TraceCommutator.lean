module

public import Muskat.One.TracePoisson

@[expose] public section

/-! # The cutoff error in the weighted trace pairing

The symmetric kernel identity factors the commutator into two differences
of the fixed cutoff. Only pairs separated by at least the core radius can
see the singular part of the reciprocal weight.
-/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory Metric Real
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem lipschitz_mul_of_compact {f g : ℝ → ℝ} {K L : ℝ≥0} (hf : LipschitzWith K f) (hg : LipschitzWith L g)
    (hc : HasCompactSupport f) (hd : HasCompactSupport g) : ∃ C : ℝ≥0, LipschitzWith C (f*g) := by
  obtain ⟨A,hA⟩ := hf.continuous.bounded_above_of_compact_support hc
  obtain ⟨B,hB⟩ := hg.continuous.bounded_above_of_compact_support hd
  have ha := (norm_nonneg _).trans (hA 0)
  have hb := (norm_nonneg _).trans (hB 0)
  let c := A*(L:ℝ)+(K:ℝ)*B
  have hC : 0 ≤ c := by dsimp [c]; positivity
  refine ⟨⟨c,hC⟩,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  have H := norm_sub_le_norm_sub_add_norm_sub (f x*g x) (f x*g y) (f y*g y)
  rw [← mul_sub,← sub_mul,norm_mul,norm_mul] at H
  have h₁ := mul_le_mul (hA x) (hg.dist_le_mul x y) (norm_nonneg (g x-g y)) ha
  have h₂ := mul_le_mul (hf.dist_le_mul x y) (hB y) (norm_nonneg (g y))
    (mul_nonneg K.coe_nonneg dist_nonneg)
  change ‖f x*g x-f y*g y‖ ≤ c*dist x y
  dsimp [c]
  exact H.trans ((add_le_add h₁ h₂).trans_eq (by ring))

theorem commutator_algebra (f χ : ℝ → ℝ) (u v : ℝ) :
    traceKernel (χ*f) (fun u => (χ*f) u / u^2) (u,v) -
    traceKernel f (fun u => χ u*((χ*f) u/u^2)) (u,v) =
    f u*f v*((χ u-χ v)*(χ u/u^2-χ v/v^2)/(u-v)^2) := by
  simp only [traceKernel,Pi.mul_apply]
  ring

theorem commutator_core {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s)
    {f χ E : ℝ → ℝ} (hf : ∀ u, f u ∈ Icc 0 s) (hχ : ∀ u, χ u ∈ Icc 0 1)
    (hc : ∀ u, |u| < 2*a → χ u=1) (hE : ∀ u, |E u| ≤ χ u/u^2)
    (hEz : ∀ u, a ≤ |u| → E u = 0)
    {K : Set ℝ} (hK : Function.support f ⊆ K) (u v : ℝ) :
    f u*f v*|(χ u-χ v)*E u/(u-v)^2| ≤
      (s/a^2)*((χ*f) u/u^2)*K.indicator 1 v := by
  have ht : 0 ≤ (χ*f) u/u^2 := div_nonneg (mul_nonneg (hχ _).1 (hf _).1) (sq_nonneg _)
  have h0 : 0 ≤ (s/a^2)*((χ*f) u/u^2)*K.indicator 1 v :=
    mul_nonneg (mul_nonneg (div_nonneg hs (sq_nonneg _)) ht) (indicator_nonneg (fun _ _ => zero_le_one) _)
  by_cases hvK : v ∈ K
  · rw [indicator_of_mem hvK,Pi.one_apply,mul_one]
    by_cases h : a ≤ |u|
    · simpa only [hEz u h,mul_zero,zero_div,abs_zero,mul_zero] using
        (mul_nonneg (div_nonneg hs (sq_nonneg _)) ht)
    have h₁ : |u| < a := lt_of_not_ge h
    by_cases h' : |v| < 2*a
    · rw [hc _ (h₁.trans (by linarith)),hc _ h',sub_self,zero_mul,zero_div,abs_zero,mul_zero]
      exact mul_nonneg (div_nonneg hs (sq_nonneg _)) ht
    have hu : a ≤ |u-v| := by
      have hh := abs_sub_abs_le_abs_sub v u
      rw [abs_sub_comm v u] at hh
      linarith [le_of_not_gt h']
    have hd : a^2 ≤ (u-v)^2 := by simpa only [sq_abs] using (sq_le_sq₀ ha.le (abs_nonneg _)).mpr hu
    have hχ' : |χ u-χ v| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ u).1,(hχ v).2],
      by linarith [(hχ u).2,(hχ v).1]⟩
    rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (u-v))]
    calc
      _ ≤ f u*s*((1*(χ u/u^2))/a^2) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_left (hf v).2 (hf u).1)
          (div_le_div₀ (mul_nonneg zero_le_one (div_nonneg (hχ u).1 (sq_nonneg _)))
            (mul_le_mul hχ' (hE _) (abs_nonneg _) zero_le_one) (sq_pos_of_pos ha) hd)
          (div_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (sq_nonneg _)) (mul_nonneg (hf u).1 hs)
      _ = _ := by simp only [Pi.mul_apply]; ring
  · have hfv : f v = 0 := by by_contra hn; exact hvK (hK hn)
    simpa only [hfv,mul_zero,zero_mul] using h0

/-- Uniform error with a regularized reciprocal weight ψ. Only χ, ψ, the
core radius a and the fixed support K occur in the constants. -/
theorem weighted_trace_commutator {χ ψ : ℝ → ℝ} {C D : ℝ≥0} (hχL : LipschitzWith C χ)
    (hψL : LipschitzWith D ψ) (hχC : HasCompactSupport χ) (hψC : HasCompactSupport ψ)
    {a : ℝ} (ha : 0 < a) (hχ : ∀ u, χ u ∈ Icc 0 1) (hc : ∀ u, |u| < 2*a → χ u=1)
    (hE : ∀ u, |χ u/u^2-ψ u| ≤ χ u/u^2) (hEz : ∀ u, a ≤ |u| → χ u/u^2 = ψ u)
    {K : Set ℝ} (hK : IsCompact K) : ∃ A ≥ 0, ∃ B ≥ 0, ∀ {s : ℝ}, 0 ≤ s →
      ∀ {f : ℝ → ℝ} {L : ℝ≥0}, LipschitzWith L f → Function.support f ⊆ K → 0 ∉ tsupport f →
      (∀ u, f u ∈ Icc 0 s) →
      tracePairing (χ*f) (fun u => (χ*f) u/u^2) ≤
        tracePairing f (fun u => χ u*((χ*f) u/u^2)) + A*s*traceMoment (χ*f) + B*s^2 := by
  let k : ℝ → ℝ := K.indicator 1
  have ik : Integrable k := (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
  have it := (integrable_traceKernel hχL hψL hχC hψC).norm
  let A := (∫ u, k u)/(a^2*π)
  let B := (∫ z, ‖traceKernel χ ψ z‖ ∂volume.prod volume)/(2*π)
  have hA : 0 ≤ A := div_nonneg (integral_nonneg (indicator_nonneg (fun _ _ => zero_le_one))) (by positivity)
  have hB : 0 ≤ B := div_nonneg (integral_nonneg (fun _ => norm_nonneg _)) (by positivity)
  refine ⟨A,hA,B,hB,?_⟩
  intro s hs f L hf hfK hf₀ hF
  let g := χ*f
  let w (u : ℝ) := g u/u^2
  have hfc : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal hfK hK.isClosed)
  have hgc : HasCompactSupport g := hfc.mul_left
  obtain ⟨M,hg⟩ := lipschitz_mul_of_compact hχL hf hχC hfc
  have hg₀ : 0 ∉ tsupport g := fun hz => hf₀ (tsupport_mul_subset_right (f := χ) (g := f) hz)
  let g₁ (u : ℝ) := g u/u
  have hg₁c : HasCompactSupport g₁ := hgc.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset g)
  obtain ⟨M₁,hg₁⟩ := lipschitz_div_id hg hgc hg₀
  obtain ⟨M₂,h₂⟩ := lipschitz_div_id hg₁ hg₁c (fun hz => hg₀ (tsupport_div_id_subset g hz))
  have hew : (fun x => g₁ x/x) = w := by funext x; dsimp [w,g₁]; ring
  rw [hew] at h₂
  have hwc : HasCompactSupport w := hew ▸ hg₁c.of_isClosed_subset (isClosed_tsupport _) (tsupport_div_id_subset g₁)
  have iw : Integrable w volume := h₂.continuous.integrable_of_hasCompactSupport hwc
  obtain ⟨M₃,h₃⟩ := lipschitz_mul_of_compact hχL h₂ hχC hwc
  have i₁ := integrable_traceKernel hg h₂ hgc hwc
  have i₂ := integrable_traceKernel hf h₃ hfc hwc.mul_left
  let E (u : ℝ) := χ u/u^2-ψ u
  have hcore := commutator_core ha hs hF hχ hc hE (fun u hu => sub_eq_zero.mpr (hEz u hu)) hfK
  have hp (z : ℝ × ℝ) :
      traceKernel g w z-traceKernel f (χ*w) z ≤ s^2*‖traceKernel χ ψ z‖ +
      (s/a^2)*(w z.1*k z.2 + k z.1*w z.2) := by
    rcases z with ⟨u,v⟩
    rw [show traceKernel g w (u,v)-traceKernel f (χ*w) (u,v) =
      f u*f v*((χ u-χ v)*(χ u/u^2-χ v/v^2)/(u-v)^2) from commutator_algebra f χ u v]
    let d := χ u-χ v
    have he : f u*f v*(d*(χ u/u^2-χ v/v^2)/(u-v)^2) =
        f u*f v*traceKernel χ ψ (u,v) + f u*f v*(d*E u/(u-v)^2) -
        f v*f u*((χ v-χ u)*(-E v)/(v-u)^2) := by
      dsimp [d,E,traceKernel]; rw [show (v-u)^2=(u-v)^2 by ring]; ring
    change f u*f v*(d*_ /_) ≤ _
    rw [he]
    have hreg : f u*f v*traceKernel χ ψ (u,v) ≤ s^2*‖traceKernel χ ψ (u,v)‖ :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg (hF u).1 (hF v).1)).trans
        (mul_le_mul_of_nonneg_right ((mul_le_mul (hF u).2 (hF v).2 (hF v).1 hs).trans_eq (sq s).symm) (abs_nonneg _))
    have hu := (mul_le_mul_of_nonneg_left (le_abs_self (d*E u/(u-v)^2)) (mul_nonneg (hF u).1 (hF v).1)).trans
      (hcore u v)
    have hsv := hcore v u
    have hv := (mul_le_mul_of_nonneg_left (le_abs_self ((χ v-χ u)*E v/(v-u)^2))
      (mul_nonneg (hF v).1 (hF u).1)).trans hsv
    change f v*f u*((χ v-χ u)*E v/(v-u)^2) ≤ s/a^2*w v*k u at hv
    change f u*f v*(d*E u/(u-v)^2) ≤ s/a^2*w u*k v at hu
    simp only [mul_neg,neg_div,mul_neg,sub_neg_eq_add,Prod.fst,Prod.snd]
    nlinarith only [hreg,hu,hv]
  have ireg := it.const_mul (s^2)
  have imix : Integrable (fun z : ℝ × ℝ => (s/a^2)*(w z.1*k z.2 + k z.1*w z.2)) (volume.prod volume) :=
    ((iw.mul_prod ik).add (ik.mul_prod iw)).const_mul (s/a^2)
  have H := integral_mono (i₁.sub i₂) (ireg.add imix) hp
  change (∫ z, traceKernel g w z-traceKernel f (χ*w) z ∂volume.prod volume) ≤
    ∫ z, s^2*‖traceKernel χ ψ z‖+(s/a^2)*(w z.1*k z.2+k z.1*w z.2) ∂volume.prod volume at H
  rw [integral_sub i₁ i₂, integral_add ireg imix, integral_const_mul, integral_const_mul,
    integral_add (iw.mul_prod ik) (ik.mul_prod iw),integral_prod_mul,integral_prod_mul] at H
  change (∫ z, traceKernel g w z ∂volume.prod volume)/(2*π) ≤
    (∫ z, traceKernel f (χ*w) z ∂volume.prod volume)/(2*π) + A*s*(∫ u, w u) + B*s^2
  dsimp only [A,B]
  field_simp [Real.pi_ne_zero,ha.ne'] at H ⊢
  nlinarith only [H]

end Muskat.Proof
