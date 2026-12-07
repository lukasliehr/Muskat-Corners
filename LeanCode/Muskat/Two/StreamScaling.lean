module

public import Muskat.Two.FlatStream
public import Muskat.Two.ScaleDrift

@[expose] public section

/-! Exact centered rescaling of the corrected stream. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Muskat.Two

theorem logKernel_smul (r : ℝ) (ζ : ℂ) : logKernel (r • ζ) = logKernel ζ / r := by
  simp [logKernel,Complex.real_smul,mul_inv_rev,← Complex.ofReal_inv,div_eq_mul_inv]

/-- Recenter at any point in the plane and apply the same dilation to both
coordinates. The old horizontal reference phase turns into a flat graph
whose corrected stream vanishes. -/
theorem correctedStream_scale {g : ℝ → ℝ} {H r : ℝ} (hg : Continuous g) (hH : ∀ x, |g x| ≤ H)
    (c : ℝ) (z Z : ℂ) (hr : 0 < r) :
    correctedStream c g (z+r • Z) - correctedStream c g z =
      r * correctedStream c (fun x => (g (z.re+r*x)-z.im)/r) Z := by
  let G (x : ℝ) := (g (z.re+r*x)-z.im)/r
  let h := -z.im/r
  let j := fun _ : ℝ => h
  let Φ (ζ : ℂ) := z + r • ζ
  have hc : Continuous G := by unfold G; fun_prop
  have hG (x) : |G x| ≤ (H+|z.im|)/r := by
    dsimp [G]; rw [abs_div,abs_of_pos hr]
    exact div_le_div_of_nonneg_right ((abs_sub ..).trans (add_le_add_left (hH _) _)) hr.le
  let K (z ζ : ℂ) := (logKernel (z-ζ)-logKernel (-ζ))
  let D (ζ : ℂ) := stripSource g ζ * (K (z+r • Z) ζ-K z ζ)
  have he (ζ : ℂ) : stripSource g (Φ ζ) = stripSource G ζ-stripSource j ζ := by
    have hg' : Φ ζ ∈ below g ↔ ζ ∈ below G := by
      change (z+r • ζ).im < g (z+r • ζ).re ↔ ζ.im < (g (z.re+r*ζ.re)-z.im)/r
      simp only [lt_div_iff₀ hr,Complex.add_im,Complex.add_re,Complex.real_smul,
        Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
      constructor <;> intro hh <;> linarith
    have hj' : Φ ζ ∈ below (fun _ => 0) ↔ ζ ∈ below j := by
      change (z+r • ζ).im < 0 ↔ ζ.im < -z.im/r
      simp only [lt_div_iff₀ hr,Complex.add_im,Complex.real_smul,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,zero_mul,add_zero]
      constructor <;> intro hh <;> linarith
    by_cases h₁ : ζ ∈ below G <;> by_cases h₂ : ζ ∈ below j <;>
      (simp_all [stripSource,Set.indicator] <;> ring)
  have hd (ζ : ℂ) : D (Φ ζ) = ((stripSource G ζ * K Z ζ)-(stripSource j ζ * K Z ζ))/r := by
    dsimp only [D,K]
    rw [he,show z+r • Z-Φ ζ = r • (Z-ζ) by dsimp [Φ]; ring,
      show z-Φ ζ = r • (-ζ) by dsimp [Φ]; simp,logKernel_smul,logKernel_smul]
    ring
  have hchange : (∫ ζ, D ζ) = r^2*(∫ ζ, D (Φ ζ)) := by
    have hh := volume.integral_comp_smul_of_nonneg (fun ζ : ℂ => D (z+ζ)) r (hR := hr.le)
    simp only [Complex.finrank_real_complex,smul_eq_mul,integral_add_left_eq_self] at hh
    change (∫ ζ, D ζ) = r^2*(∫ ζ, D (z+r • ζ))
    rw [hh]
    field_simp [hr.ne']
  have hi (q : ℂ) : Integrable (fun ζ => stripSource g ζ*K q ζ) := integrable_kernelDifference hg hH q
  have hiG : Integrable (fun ζ => stripSource G ζ*K Z ζ) := integrable_kernelDifference hc hG Z
  have hij : Integrable (fun ζ => stripSource j ζ*K Z ζ) :=
    integrable_kernelDifference (H := |h|) continuous_const (fun _ => le_rfl) Z
  have hflat := correctedStream_flat c h Z
  rw [correctedStream_eq (H := |h|) continuous_const (fun _ => le_rfl)] at hflat
  change -c * (∫ ζ, stripSource j ζ*K Z ζ) = 0 at hflat
  rw [correctedStream_eq hg hH,correctedStream_eq hg hH,correctedStream_eq hc hG]
  change -c*(∫ ζ, stripSource g ζ*K (z+r • Z) ζ) - -c*(∫ ζ, stripSource g ζ*K z ζ) =
    r*(-c*(∫ ζ, stripSource G ζ*K Z ζ))
  rw [← mul_sub,← integral_sub (hi _) (hi _)]
  simp_rw [← mul_sub]
  change -c*(∫ ζ, D ζ) = _
  rw [hchange]
  simp only [hd,integral_div,integral_sub hiG hij]
  field_simp [hr.ne']
  linear_combination -hflat

/-- After centering and rescaling, the stream has a constant, the normalized
nonlinear term and the linear potential of exactly the scale-r drift. -/
theorem centeredStream_eq {g : ℝ → ℝ} {H r : ℝ} (hg : Continuous g) (hH : ∀ x, |g x| ≤ H)
    (c : ℝ) (z Z : ℂ) (hr : 0 < r) :
    correctedStream c g (z+r • Z) =
      correctedStream c g z +
        r * renormalizedStream c (fun x => (g (z.re+r*x)-z.im)/r) Z +
        r * (Z * centeredDrift c g z r).re := by
  have h := correctedStream_scale hg hH c z Z hr
  rw [centeredDrift_eq_rescaled c g z hr]
  unfold correctedStream at h
  unfold correctedStream
  linarith

/-- A bounded height has a sublinear corrected stream at infinity. Uniformity
on each rescaled disk controls the derivative of the stream against expanding
test bumps, even before identifying any pointwise velocity. -/
theorem correctedStream_blowdown {g : ℝ → ℝ} {H : ℝ} (hg : Continuous g) (hH : ∀ x, |g x| ≤ H)
    (c B : ℝ) :
    TendstoUniformlyOn
      (fun (n : ℕ) (Z : ℂ) => correctedStream c g ((n+1 : ℝ) • Z)/(n+1 : ℝ))
      (fun _ => 0) atTop (Metric.closedBall 0 B) := by
  let R (n : ℕ) : ℝ := n+1
  let G (n : ℕ) (x : ℝ) := g (R n*x)/R n
  have hp (n) : 0 < R n := by dsimp [R]; positivity
  have hH₀ := (abs_nonneg _).trans (hH 0)
  have hc (n) : Continuous (G n) := by unfold G; fun_prop
  have hbound (n x) : |G n x| ≤ H/R n := by
    dsimp only [G]; rw [abs_div,abs_of_pos (hp n)]
    exact div_le_div_of_nonneg_right (hH _) (hp n).le
  have hbound' (n x) : |G n x| ≤ H := (hbound n x).trans
    (div_le_self hH₀ (by dsimp [R]; linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hi : Tendsto (fun n => H/R n) atTop (𝓝 0) := by
    apply tendsto_const_nhds.div_atTop
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hl (x) : Tendsto (fun n => G n x) atTop (𝓝 0) :=
    squeeze_zero_norm' (.of_forall fun n => hbound n x) hi
  have hV := (tendstoLocallyUniformly_iff_forall_isCompact.mp
    (renormalizedKernel continuous_const hc hl c)) _ (isCompact_closedBall (0:ℂ) B)
  have hD := affineDrift_tendsto continuous_const hc hbound' hl c
  have hd0 : affineDrift c (fun _ => 0) = 0 := by simp [affineDrift,driftDensity,stripSource]
  rw [hd0] at hD
  have hV0 (Z : ℂ) : renormalizedStream c (fun _ => 0) Z = 0 := by simp [renormalizedStream,stripSource]
  have hw0 : correctedStream c g 0 = 0 := by simp [correctedStream,renormalizedStream,kernelBracket]
  have heq (n : ℕ) (Z : ℂ) : correctedStream c g ((n+1 : ℝ) • Z)/(n+1 : ℝ) = correctedStream c (G n) Z := by
    have hh := correctedStream_scale hg hH c 0 Z (hp n)
    simp only [zero_add,hw0,sub_zero,Complex.zero_re,Complex.zero_im] at hh
    apply (div_eq_iff (hp n).ne').mpr
    calc
      _ = R n * correctedStream c (G n) Z := hh
      _ = _ := mul_comm _ _
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε he
  have hD' : ∀ᶠ n in atTop, B*‖affineDrift c (G n)‖ < ε/2 := by
    have hh := hD.norm.const_mul B
    simp only [norm_zero,mul_zero] at hh
    exact hh.eventually_lt_const (by linarith)
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hV (ε/2) (by linarith),hD'] with n hn hd
  intro Z hZ
  have hb : ‖Z‖ ≤ B := by simpa using hZ
  have hh := hn Z hZ
  simp only [hV0,dist_zero_left] at hh
  rw [heq,dist_zero_left,correctedStream]
  apply (norm_add_le ..).trans_lt
  have hlin := Complex.abs_re_le_norm (Z*affineDrift c (G n))
  rw [norm_mul] at hlin
  rw [Real.norm_eq_abs ((Z * affineDrift c (G n)).re)]
  linarith [mul_le_mul_of_nonneg_right hb (norm_nonneg (affineDrift c (G n)))]

end Muskat.Two
