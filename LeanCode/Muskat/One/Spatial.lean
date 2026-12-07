module

public import Muskat.One.Increments

@[expose] public section

/-! # Spatial cone monotonicity and the preserved Lipschitz bound -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

/-- Translation covariance of the weak Laplacian on the whole plane. -/
theorem WeakLap.translate {u g : ℂ → ℝ} (hu : WeakLap univ u g) (e : ℂ) :
    WeakLap univ (fun z => u (z+e)) (fun z => g (z+e)) := by
  intro φ hφ
  let ψ := fun z : ℂ => φ (z-e)
  have hψ : IsTestOn univ ψ := ⟨hφ.1.comp (contDiff_id.sub contDiff_const),
    by simpa [ψ, sub_eq_add_neg, Function.comp_def] using hφ.2.1.comp_homeomorph (Homeomorph.addRight (-e)), subset_univ _⟩
  have hφ' : ContDiff ℝ 2 φ := hφ.1.of_le (by decide)
  have hΔ (z : ℂ) : (Δ ψ) z = (Δ φ) (z-e) := by
    have he : ψ = fun w : ℂ => (fun x : ℂ => φ (0-x)) (e-w) := by ext w; simp [ψ]
    rw [he, laplacian_const_sub_comp (k := fun x => φ (0-x)) (hφ'.comp (contDiff_const.sub contDiff_id)),
      laplacian_const_sub_comp hφ']
    simp
  have h := hu ψ hψ
  simp only [setIntegral_univ] at h ⊢
  have L := integral_add_right_eq_self (μ := volume) (fun z => u z * (Δ ψ) z) e
  have R := integral_add_right_eq_self (μ := volume) (fun z => g z * ψ z) e
  simp only [hΔ, ψ, add_sub_cancel_right] at L R h
  exact L.trans (h.trans R.symm)

/-- A displacement inside the upward Lipschitz cone decreases the potential. -/
theorem witness_cone_mono (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t : ℝ} (ht : 0 ≤ t) (e : ℂ) (he : L * |e.re| ≤ e.im) (z : ℂ) :
    witness S t (z+e) ≤ witness S t z := by
  rcases ht.eq_or_lt with rfl | ht
  · simp
  let w := witness S t
  let u := fun z : ℂ => w (z+e)
  let U := {z | w z < u z}
  let A := below (S.f t) \ below (S.f 0)
  let g := A.indicator (fun _ => (1 : ℝ))
  have cW : Continuous w := witness_continuous S t
  have cU : Continuous u := cW.comp (continuous_id.add continuous_const)
  have ho : IsOpen U := isOpen_lt cW cU
  have hmA : MeasurableSet A := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet
  have hg : LocallyIntegrable g := continuous_const.locallyIntegrable.indicator hmA
  have hmA' : MeasurableSet ((fun z : ℂ => z+e) ⁻¹' A) := hmA.preimage (measurable_id.add measurable_const)
  have hg' : LocallyIntegrable (fun z : ℂ => g (z+e)) := by
    exact (continuous_const (y := (1 : ℝ))).locallyIntegrable.indicator hmA'
  have base : ∀ {y : ℂ}, y+e ∈ below (S.f 0) → y ∈ below (S.f 0) := by
    intro y hy
    have hb := hL.dist_le_mul (y.re+e.re) y.re
    simp only [Real.dist_eq, add_sub_cancel_left] at hb
    have hn := (le_abs_self _).trans hb
    change y.im + e.im < S.f 0 (y.re+e.re) at hy
    change y.im < S.f 0 y.re
    linarith
  have hweak : WeakLap univ w g := witness_weak S ht.le
  have hd := ((hweak.translate e).sub hweak cU.locallyIntegrable cW.locallyIntegrable hg' hg).mono (subset_univ U)
  have hsub : WeakSubharmonic U (u-w) := by
    apply hd.subharmonic
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    have hs : y ∈ A → y+e ∈ A := fun ⟨_, hn⟩ =>
      ⟨(witness_pos_iff S ht _).mp ((witness_nonneg S t y).trans_lt hy), fun h => hn (base h)⟩
    change 0 ≤ g (y+e) - g y
    by_cases h : y ∈ A
    · simp [g, h, hs h]
    · by_cases h' : y+e ∈ A <;> simp [g, h, h']
  obtain ⟨H, hH⟩ := S.bounded
  have hline : ∀ y ∈ U, y.im ≤ t + H - e.im := by
    intro y hy
    have hp := (witness_pos_iff S ht _).mp ((witness_nonneg S t y).trans_lt hy)
    have hb := (height_flat_bounds S ht.le hH (y+e).re).2
    rw [Complex.add_im] at hp
    linarith
  obtain ⟨C, hC⟩ := witness_flat_remainder S ht.le
  have hbound (y : ℂ) : u y - w y ≤ 2*C := by
    have he₀ := (mul_nonneg L.coe_nonneg (abs_nonneg e.re)).trans he
    have h₁ := (abs_le.mp (hC (y+e))).2
    have h₂ := (abs_le.mp (hC y)).1
    have hdiff : max 0 (-(y+e).im) ≤ max 0 (-y.im) := max_le_max_left _ (by simp [he₀])
    change witness S t (y+e) - witness S t y ≤ 2*C
    linarith [mul_le_mul_of_nonneg_left hdiff ht.le]
  by_contra! hz
  have hmax := weak_halfplane_maximum ho hline (fun y _ => hbound y) (cU.sub cW).continuousOn hsub
    (fun y hy => sub_nonpos.mpr (le_of_not_gt (ho.frontier_eq ▸ hy : y ∈ closure U \ U).2)) z hz
  exact hz.not_ge (sub_nonpos.mp hmax)

/-- The spatial Lipschitz constant of the initial datum works at every later time. -/
theorem graph_lipschitz (S : OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t : ℝ} (ht : 0 ≤ t) : LipschitzWith L (S.f t) := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hL
  apply LipschitzWith.of_le_add_mul L
  intro x y
  let e : ℂ := ⟨x-y, L * dist x y⟩
  let z := apex (S.f t) y
  have he : L * |e.re| ≤ e.im := by simp [e, Real.dist_eq]
  have h := witness_cone_mono S hL ht.le e he z
  have hp : ¬0 < witness S t z := fun hp => (lt_irrefl (S.f t y)) ((witness_pos_iff S ht _).mp hp)
  have hn := le_of_not_gt fun h' => hp (lt_of_lt_of_le ((witness_pos_iff S ht (z+e)).mpr h') h)
  simpa [z, e, apex] using hn

end Muskat.Proof
