module

public import Muskat.Two.KernelContinuity
public import Muskat.Two.Darcy

@[expose] public section

/-! Affine correction to the logarithmic stream for bounded graphs. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Muskat.Two

/-- Complex encoding of the two components of the affine drift.
Multiplication by z followed by real part gives its linear potential. -/
def driftDensity (g : ℝ → ℝ) (ζ : ℂ) : ℂ :=
  if 1 < ‖ζ‖ then (stripSource g ζ : ℂ) / ζ^2 else 0

def affineDrift (c : ℝ) (g : ℝ → ℝ) : ℂ := (c : ℂ) * ∫ ζ, driftDensity g ζ

def correctedStream (c : ℝ) (g : ℝ → ℝ) (z : ℂ) : ℝ :=
  renormalizedStream c g z + (z * affineDrift c g).re

def stripMajorant (H : ℝ) (ζ : ℂ) : ℝ :=
  (2*(1 + ζ.re^2)⁻¹) * (Icc (-H) H).indicator (fun _ => 1) ζ.im

theorem integrable_stripMajorant (H : ℝ) : Integrable (stripMajorant H) := by
  have h := (integrable_inv_one_add_sq.const_mul 2).mul_prod
    ((integrableOn_const (μ := (volume : Measure ℝ)) (s := Icc (-H) H) (C := (1 : ℝ)) isCompact_Icc.measure_lt_top.ne).integrable_indicator
      (measurableSet_Icc (a := -H) (b := H)))
  rw [← Measure.volume_eq_prod] at h
  exact (Complex.volume_preserving_equiv_real_prod.integrable_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding).mpr h

theorem stripSource_zero_outside {H : ℝ} {g : ℝ → ℝ} (hH : ∀ x, |g x| ≤ H)
    (ζ : ℂ) (hζ : ζ.im ∉ Icc (-H) H) : stripSource g ζ = 0 := by
  have hnon := (abs_nonneg (g ζ.re)).trans (hH ζ.re)
  obtain ⟨hl,hu⟩ := abs_le.mp (hH ζ.re)
  by_cases hh : ζ.im < -H
  · have h1 := hh.trans_le hl
    have h2 : ζ.im < 0 := by linarith
    simp [stripSource,below,h1,h2]
  · have h1 : H < ζ.im := lt_of_not_ge (fun h => hζ ⟨le_of_not_gt hh,h⟩)
    simp [stripSource,below,(hu.trans h1.le).not_gt,(hnon.trans h1.le).not_gt]

theorem measurable_driftDensity {g : ℝ → ℝ} (hg : Continuous g) :
    Measurable (driftDensity g) := by
  unfold driftDensity
  exact Measurable.ite ((isOpen_lt continuous_const continuous_norm).measurableSet)
    ((Complex.measurable_ofReal.comp (measurable_stripSource hg)).div (measurable_id.pow_const _))
    measurable_const

theorem driftDensity_bound {H : ℝ} {g : ℝ → ℝ} (hH : ∀ x, |g x| ≤ H) (ζ : ℂ) :
    ‖driftDensity g ζ‖ ≤ stripMajorant H ζ := by
  by_cases hζ : ζ.im ∈ Icc (-H) H
  · rw [stripMajorant,indicator_of_mem hζ,mul_one,driftDensity]
    split_ifs with h
    · rw [norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      calc
        _ ≤ 1 / ‖ζ‖^2 := by gcongr; exact abs_stripSource_le _ _
        _ ≤ _ := by
          rw [← div_eq_mul_inv]
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          have hr := Complex.abs_re_le_norm ζ
          nlinarith [sq_abs ζ.re,mul_self_le_mul_self (abs_nonneg ζ.re) hr]
    · simp only [norm_zero]
      positivity
  · simp [driftDensity,stripMajorant,hζ,stripSource_zero_outside hH ζ hζ]

theorem integrable_driftDensity {H : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) : Integrable (driftDensity g) :=
  (integrable_stripMajorant H).mono' (measurable_driftDensity hg).aestronglyMeasurable
    (Eventually.of_forall (driftDensity_bound hH))

/-- The selected explicit affine coefficient is continuous under pointwise
graph convergence with a common height bound. -/
theorem affineDrift_tendsto {g : ℝ → ℝ} {f : ℕ → ℝ → ℝ} {H : ℝ}
    (hg : Continuous g) (hf : ∀ n, Continuous (f n)) (hH : ∀ n x, |f n x| ≤ H)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (𝓝 (g x))) (c : ℝ) :
    Tendsto (fun n => affineDrift c (f n)) atTop (𝓝 (affineDrift c g)) := by
  apply Tendsto.const_mul
  apply tendsto_integral_of_dominated_convergence (stripMajorant H)
    (fun n => (measurable_driftDensity (hf n)).aestronglyMeasurable) (integrable_stripMajorant _)
    (fun n => .of_forall (driftDensity_bound (hH n)))
  filter_upwards [Proof.ae_eventually_indicator_below hg.measurable hlim] with ζ hζ
  apply tendsto_const_nhds.congr'
  filter_upwards [hζ] with n hn
  simp only [driftDensity,stripSource,hn]

theorem drift_subtraction (g : ℝ → ℝ) (z ζ : ℂ) :
    stripSource g ζ * (logKernel (z-ζ)-logKernel (-ζ)) =
      stripSource g ζ * kernelBracket z ζ - (z * driftDensity g ζ).re := by
  unfold kernelBracket driftDensity
  split_ifs <;> simp only [div_eq_mul_inv, ← mul_assoc,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.zero_re,Complex.zero_im] <;> ring

/-- For bounded graphs, subtracting just the constant value at infinity
already makes the stream integrand absolutely integrable. -/
theorem integrable_kernelDifference {H : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (z : ℂ) :
    Integrable (fun ζ => stripSource g ζ * (logKernel (z-ζ)-logKernel (-ζ))) := by
  simp_rw [drift_subtraction]
  exact (integrable_renormalizedStream hg z).sub
    (Complex.reCLM.integrable_comp ((integrable_driftDensity hg hH).const_mul z))

/-- Adding the affine drift gives the integral of the kernel difference with
only the constant subtracted. All terms are absolutely convergent. -/
theorem correctedStream_eq {H : ℝ} {g : ℝ → ℝ} (hg : Continuous g)
    (hH : ∀ x, |g x| ≤ H) (c : ℝ) (z : ℂ) :
    correctedStream c g z = -c * ∫ ζ, stripSource g ζ * (logKernel (z-ζ)-logKernel (-ζ)) := by
  let L (ζ : ℂ) : ℝ := (z * driftDensity g ζ).re
  have hD := integrable_driftDensity hg hH
  have hi : Integrable L := Complex.reCLM.integrable_comp (hD.const_mul z)
  have hcorr : (z * affineDrift c g).re = c*(∫ ζ, L ζ) := by
    rw [affineDrift,mul_left_comm,Complex.re_ofReal_mul]
    congr 1
    rw [← integral_const_mul]
    exact (integral_re (hD.const_mul z)).symm
  dsimp only [L] at hi hcorr
  simp only [correctedStream,renormalizedStream,drift_subtraction,integral_sub (integrable_renormalizedStream hg z) hi,hcorr]
  ring

/-- For bounded graphs of a flow the explicit, normalized stream is jointly
continuous on the relative time set and the entire plane. -/
theorem continuous_correctedStream {I : Set ℝ} (S : TwoFluid I) (c : ℝ) :
    Continuous (fun w : I × ℂ => correctedStream c (S.f w.1) w.2) := by
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨L,hL⟩ := S.lipschitz
  apply continuous_iff_continuousAt.mpr
  intro w
  apply tendsto_iff_seq_tendsto.mpr
  intro s hs
  have ht := continuous_fst.continuousAt.tendsto.comp hs
  have hz := continuous_snd.continuousAt.tendsto.comp hs
  have hf (x : ℝ) : Tendsto (fun n => S.f (s n).1 x) atTop (𝓝 (S.f w.1 x)) := by
    have hmap : Tendsto (fun n => ((s n).1,x)) atTop (𝓝 (w.1,x)) := ht.prodMk_nhds tendsto_const_nhds
    exact (continuousHeight S).continuousAt.tendsto.comp hmap
  have hg := (hL _ w.1.2).continuous
  have hgn (n : ℕ) := (hL _ (s n).1.2).continuous
  have hdrift := affineDrift_tendsto hg hgn (fun n => hH _ (s n).1.2) hf c
  have hspat : ContinuousAt (renormalizedStream c (S.f w.1)) w.2 := by
    rw [ContinuousAt,tendsto_iff_dist_tendsto_zero]
    apply squeeze_zero' (.of_forall fun _ => dist_nonneg) (.of_forall fun z => stream_dist_le_kernelDist hg c z w.2)
    simpa using ((continuous_kernelBracketL1.tendsto w.2).dist
      (tendsto_const_nhds (x := (integrable_kernelBracket w.2).toL1 _))).const_mul |c|
  have hV := (renormalizedKernel hg hgn hf c).tendsto_comp hspat hz
  exact hV.add (Complex.continuous_re.continuousAt.tendsto.comp (hz.mul hdrift))

end Muskat.Two
