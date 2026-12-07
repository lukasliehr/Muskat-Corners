module

public import Muskat.Two.SpatialDifferences

@[expose] public section

/-! Lower semicontinuity of weighted disk energy with locally weak gradients
and moving, bounded, positive conductivities. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem WeakLocally.sub_fixed {D : ℕ → ℂ → ℂ} {G F : ℂ → ℂ} (h : WeakLocally D G)
    (hD : ∀ n K, IsCompact K → MemLp (D n) 2 (volume.restrict K))
    (hF : ∀ K, IsCompact K → MemLp F 2 (volume.restrict K)) : WeakLocally (fun n => D n-F) (G-F) := by
  intro K hK
  refine ⟨(h K hK).1.sub (hF K hK),?_⟩
  intro g hg
  have he {v : ℂ → ℂ} (hv : MemLp v 2 (volume.restrict K)) :
      (∫ z in K, inner ℝ ((v-F) z) (g z)) = (∫ z in K, inner ℝ (v z) (g z))-(∫ z in K, inner ℝ (F z) (g z)) := by
    simp only [Pi.sub_apply,inner_sub_left,integral_sub (integral_inner_memLp hv hg) (integral_inner_memLp (hF K hK) hg)]
  simpa only [he (hD _ K hK),he (h K hK).1] using ((h K hK).2 g hg).sub_const (∫ z in K,inner ℝ (F z) (g z))

theorem WeakLocally.energy_le_eventually {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (h : WeakLocally D G) {K : Set ℂ} (hK : IsCompact K)
    (hD : ∀ n, MemLp (D n) 2 (volume.restrict K)) {C : ℝ} (hB : ∀ᶠ n in atTop, (∫ z in K, ‖D n z‖^2) ≤ C) :
    (∫ z in K, ‖G z‖^2) ≤ C := by
  let μ := (volume : Measure ℂ).restrict K
  let X (n) := (hD n).toLp (D n)
  let Y := (h K hK).1.toLp G
  have hw : WeakTends X Y := by
    intro g
    have H := (h K hK).2 (g : ℂ → ℂ) (Lp.memLp g)
    have h₁ (n) := lp_vec_inner (hD n) (Lp.memLp g)
    have h₂ := lp_vec_inner (h K hK).1 (Lp.memLp g)
    simp only [Lp.toLp_coeFn] at h₁ h₂
    simpa only [X,Y,h₁,h₂] using H
  have hn := hw.norm_le (C := Real.sqrt C) (hB.mono fun n hn => by
    simpa only [X,← lp_vec_norm_sq (hD n),Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hn)
  obtain ⟨j,hj⟩ := hB.exists
  have C₀ := (integral_nonneg (μ := μ) fun z => sq_nonneg ‖D j z‖).trans hj
  rw [← lp_vec_norm_sq (h K hK).1,← Real.sq_sqrt C₀]
  exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mpr hn

theorem WeakLocally.energy_le {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (h : WeakLocally D G) {K : Set ℂ} (hK : IsCompact K)
    (hD : ∀ n, MemLp (D n) 2 (volume.restrict K)) {C : ℝ} (hB : ∀ n, (∫ z in K, ‖D n z‖^2) ≤ C) :
    (∫ z in K, ‖G z‖^2) ≤ C := h.energy_le_eventually hK hD (.of_forall hB)

def weightedEnergy (m : ℂ → ℝ) (D : ℂ → ℂ) (x : ℂ) (R : ℝ) :=
  ∫ z in closedBall x R, m z * ‖D z‖^2

theorem weightedGradient_norm (m : ℂ → ℝ) (D : ℂ → ℂ) (z : ℂ) (hp : 0 ≤ m z) :
    ‖conjugateGradient (fun z => Real.sqrt (m z)) D z‖^2 = m z * ‖D z‖^2 := by
  rw [conjugateGradient,norm_smul,norm_mul,Complex.norm_I,one_mul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),
    mul_pow,Real.sq_sqrt hp]

theorem weightedGradient_mem {m : ℂ → ℝ} (hm : Measurable m) {M : ℝ} (hb : ∀ z, m z ≤ M)
    {D : ℂ → ℂ} {K : Set ℂ} (hD : MemLp D 2 (volume.restrict K)) :
    MemLp (conjugateGradient (fun z => Real.sqrt (m z)) D) 2 (volume.restrict K) := by
  apply (memLp_top_of_bound hm.sqrt.aestronglyMeasurable (Real.sqrt M) (.of_forall fun z => ?_)).smul (hD.const_mul Complex.I)
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact Real.sqrt_le_sqrt (hb z)

theorem weightedEnergy_lower {m : ℂ → ℝ} (hm : Measurable m) {l M : ℝ} (hl : 0 < l) (hb : ∀ z, l ≤ m z ∧ m z ≤ M)
    {D : ℂ → ℂ} {x : ℂ} {R : ℝ} (hd : MemLp D 2 (volume.restrict (closedBall x R))) :
    l*diskEnergy D x R ≤ weightedEnergy m D x R := by
  let K := closedBall x R
  let σ := fun z => Real.sqrt (m z)
  have he (z : ℂ) := weightedGradient_norm m D z (hl.le.trans (hb z).1)
  have hi := (weightedGradient_mem hm (fun z => (hb z).2) hd).integrable_norm_pow (p := 2) (by norm_num)
  simp_rw [he] at hi
  unfold weightedEnergy diskEnergy
  rw [← integral_const_mul]
  apply setIntegral_mono_on ((local_energy_integrable hd).const_mul _) hi measurableSet_closedBall
  intro z _
  rw [energyDensity_norm]; exact mul_le_mul_of_nonneg_right (hb z).1 (sq_nonneg _)

theorem WeakLocally.weightedEnergy_le {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ} (h : WeakLocally D G)
    {m : ℕ → ℂ → ℝ} {a : ℂ → ℝ} (hm : ∀ n, Measurable (m n)) (ha : Measurable a)
    {M : ℝ} (hmB : ∀ n z, 0 ≤ m n z ∧ m n z ≤ M) (haB : ∀ z, 0 ≤ a z)
    (hlim : ∀ᵐ z : ℂ, Tendsto (fun n => m n z) atTop (𝓝 (a z)))
    (hD : ∀ n K, IsCompact K → MemLp (D n) 2 (volume.restrict K))
    (hB : ∀ K, IsCompact K → ∃ A : ℝ, ∀ n, (∫ z in K, ‖D n z‖^2) ≤ A)
    (x : ℂ) (R : ℝ) {C : ℝ} (hE : ∀ n, weightedEnergy (m n) (D n) x R ≤ C) : weightedEnergy a G x R ≤ C := by
  let K := closedBall x R
  let hK := isCompact_closedBall x R
  let T (n : ℕ) := fun z => Real.sqrt (m n z)
  let S := fun z => Real.sqrt (a z)
  have hr (n z) : |T n z| ≤ Real.sqrt M := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (hmB n z).2
  have hc := h.conjugate hD hB (fun n => (hm n).sqrt) ha.sqrt hr (hlim.mono fun _ hz => hz.sqrt)
  have hj (n z) := weightedGradient_norm (m n) (D n) z (hmB n z).1
  have he := hc.energy_le hK (fun n => weightedGradient_mem (hm n) (fun z => (hmB n z).2) (hD n _ hK)) (C := C) (fun n => by
    simpa only [T,hj,weightedEnergy] using hE n)
  simpa only [S,weightedEnergy,weightedGradient_norm a G _ (haB _)] using he

end Muskat.Two
