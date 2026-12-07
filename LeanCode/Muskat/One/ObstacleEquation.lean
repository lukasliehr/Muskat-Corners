module

public import Muskat.One.ObstacleSource
public import Muskat.Analysis.GreenIdentity

@[expose] public section

/-! # The distributional obstacle equation of the affine energy minimizer -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff Gradient Laplacian
namespace Muskat.Proof

theorem dirichletSpace_mono {U V : Opens ℂ} (h : U ≤ V) : dirichletSpace U ≤ dirichletSpace V := by
  apply Submodule.topologicalClosure_mono
  rintro _ ⟨φ,rfl⟩
  let ψ : 𝓓(V,ℝ) := ⟨φ,φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset.trans h⟩
  exact ⟨ψ,rfl⟩

theorem lp_inner_eq_integral (u v : RealField) :
    inner ℝ u v = ∫ z : ℂ, u z * v z := by
  simp only [MeasureTheory.L2.inner_def,Real.inner_apply]

/-- Equality in the positive-part bound gives the pointwise obstacle
multiplier on both open phases. -/
theorem source_phases {h b v : RealField} (hn : 0 ≤ h) (hb : h ≤ b)
    (hs : inner ℝ h v = inner ℝ b (Lp.posPart v)) :
    ∀ᵐ z ∂(volume : Measure ℂ), (0 < v z → h z = b z) ∧ (v z < 0 → h z = 0) := by
  let q := Lp.posPart v
  let f (z : ℂ) := b z * q z - h z * v z
  have hi : Integrable f := ((Lp.memLp b).integrable_mul (Lp.memLp q)).sub ((Lp.memLp h).integrable_mul (Lp.memLp v))
  have he : ∫ z, f z = 0 := by
    change (∫ z, b z * q z - h z * v z) = 0
    have hbq : Integrable (fun z : ℂ => b z * q z) := (Lp.memLp b).integrable_mul (Lp.memLp q)
    have hhv : Integrable (fun z : ℂ => h z * v z) := (Lp.memLp h).integrable_mul (Lp.memLp v)
    rw [integral_sub hbq hhv,
      ← lp_inner_eq_integral,← lp_inner_eq_integral,hs,sub_self]
  have hnon : 0 ≤ᵐ[volume] f := by
    filter_upwards [(Lp.coeFn_nonneg _).mpr hn,(Lp.coeFn_le _ _).mpr hb,Lp.coeFn_posPart v] with z h₁ h₂ h₃
    change 0 ≤ b z * q z - h z * v z
    change q z = max (v z) 0 at h₃
    rw [h₃]
    rcases le_total 0 (v z) with hv | hv
    · rw [max_eq_left hv,sub_nonneg]; exact mul_le_mul_of_nonneg_right h₂ hv
    · rw [max_eq_right hv,mul_zero,zero_sub,neg_nonneg]; exact mul_nonpos_of_nonneg_of_nonpos h₁ hv
  have H := (integral_eq_zero_iff_of_nonneg_ae hnon hi).mp he
  filter_upwards [H,Lp.coeFn_posPart v] with z hz hq
  change b z * q z - h z * v z = 0 at hz
  change q z = max (v z) 0 at hq
  rw [hq] at hz
  constructor
  · intro hv
    rw [max_eq_left hv.le,← sub_mul] at hz
    exact (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hv.ne')).symm
  · intro hv
    rw [max_eq_right hv.le,mul_zero,zero_sub,neg_eq_zero] at hz
    exact (mul_eq_zero.mp hz).resolve_right hv.ne

theorem integrable_scalar_test (w : RealField) {U : Set ℂ} {f : ℂ → ℝ}
    (hf : IsTestOn U f) : Integrable (fun z => w z * f z) :=
  (Lp.memLp w).integrable_mul (hf.1.continuous.memLp_of_hasCompactSupport hf.2.1 (p := 2))

/-- The Hilbert pairing with a test jet agrees with integration against its
classical Laplacian, for every element of the global zero-trace space. -/
theorem weak_laplacian_pair {U : Opens ℂ} (φ : 𝓓(U,ℝ)) {v : EnergyPair}
    (hv : v ∈ dirichletSpace ⊤) :
    (∫ z : ℂ, v.1 z * (Δ (φ : ℂ → ℝ)) z) = -inner ℝ v.2 (testJet U φ).2 := by
  have hφ : IsTestOn (↑U) (φ : ℂ → ℝ) := ⟨φ.contDiff,φ.hasCompactSupport,φ.tsupport_subset⟩
  let d (e : ℂ) := spatialD e (φ : ℂ → ℝ)
  let dd (e : ℂ) := spatialD e (d e)
  have ht (e : ℂ) : IsTestOn (↑U) (d e) := spatialD_test hφ e
  have hdd (e : ℂ) : IsTestOn (↑U) (dd e) := spatialD_test (ht e) e
  have hp (e : ℂ) : (∫ z, v.1 z * dd e z) = -∫ z, inner ℝ (v.2 z) e * d e z := by
    let ψ : 𝓓(U,ℝ) := ⟨d e,(ht e).1,(ht e).2.1,(ht e).2.2⟩
    exact dirichletSpace_weakGradient hv ψ e
  have hc (e : ℂ) : Integrable (fun z : ℂ => inner ℝ (v.2 z) e * d e z) := by
    have H := ((Lp.memLp v.2).continuousLinearMap_comp (innerSL ℝ e)).integrable_mul
      ((ht e).1.continuous.memLp_of_hasCompactSupport (ht e).2.1 (μ := volume) (p := 2))
    change Integrable (fun z : ℂ => inner ℝ e (v.2 z) * d e z) at H
    simpa only [real_inner_comm e] using H
  have hsplit (z : ℂ) : (Δ (φ : ℂ → ℝ)) z = dd 1 z + dd Complex.I z :=
    laplacian_eq_spatialD ((φ.contDiff.of_le (by decide)).contDiffAt)
  simp_rw [hsplit,mul_add]
  rw [integral_add (integrable_scalar_test v.1 (hdd 1)) (integrable_scalar_test v.1 (hdd Complex.I)),
    hp,hp,← neg_add,← integral_add (hc 1) (hc Complex.I),MeasureTheory.L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [(gradient_memLp φ).coeFn_toLp] with z hz
  change (testJet U φ).2 z = ∇ (φ : ℂ → ℝ) z at hz
  change _ = inner ℝ (v.2 z) ((testJet U φ).2 z)
  rw [hz]
  let w := ∇ (φ : ℂ → ℝ) z
  have he (e : ℂ) : d e z = inner ℝ w e := inner_gradient_left.symm
  rw [he,he]
  change _ = inner ℝ (v.2 z) w
  simp only [Complex.inner,Complex.mul_re,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,
    Complex.conj_re,Complex.conj_im]
  ring

/-- A global energy lift provides the weak derivatives across the test
support. Only the perturbation must have zero trace on the prescribed domain. -/
theorem relaxed_obstacle_equation {U : Opens ℂ} {l v : EnergyPair} {b : RealField}
    (hl : l ∈ dirichletSpace ⊤) (hb : 0 ≤ b) (hv : v ∈ affineEnergy U l)
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v) :
    ∃ h : RealField, 0 ≤ h ∧ h ≤ b ∧ WeakLap U v.1 h ∧
      ∀ᵐ z ∂(volume : Measure ℂ), (0 < v.1 z → h z = b z) ∧ (v.1 z < 0 → h z = 0) := by
  obtain ⟨h,hn,hb',hs,hd⟩ := relaxed_source hb hv hmin
  refine ⟨h,hn,hb',?_,source_phases hn hb' hs⟩
  have hvg : v ∈ dirichletSpace ⊤ := by
    simpa only [sub_add_cancel] using (dirichletSpace ⊤).add_mem (dirichletSpace_mono (le_top (a := U)) hv) hl
  intro f hf
  let φ : 𝓓(U,ℝ) := ⟨f,hf.1,hf.2.1,hf.2.2⟩
  rw [setIntegral_mul_test ((tsupport_laplacian_subset f).trans hf.2.2),
    setIntegral_mul_test hf.2.2]
  change (∫ z, v.1 z * (Δ (φ : ℂ → ℝ)) z) = _
  rw [weak_laplacian_pair φ hvg,← hd _ (testJet_mem_dirichletSpace φ),lp_inner_eq_integral]
  apply integral_congr_ae
  have H : MemLp f 2 (volume : Measure ℂ) := hf.1.continuous.memLp_of_hasCompactSupport hf.2.1
  filter_upwards [H.coeFn_toLp] with z hz
  change h z * (testJet U φ).1 z = h z * f z
  exact congrArg (h z * ·) hz

end Muskat.Proof
