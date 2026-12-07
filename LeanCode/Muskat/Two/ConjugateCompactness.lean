module

public import Muskat.Two.Conjugate
public import Muskat.Two.TransmissionLimit
public import Muskat.Analysis.CompactFields

@[expose] public section

/-! Compactness for normalized families of plane conductivity solutions and
their continuous conjugates. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff ENNReal

namespace Muskat.Two

theorem inner_quarterTurn (u v : ℂ) : inner ℝ (Complex.I*u) v = inner ℝ u (-Complex.I*v) := by
  simp [Complex.inner,Complex.mul_re,Complex.mul_im]; ring

theorem WeakLocally.conjugate {D : ℕ → ℂ → ℂ} {G : ℂ → ℂ} {c : ℕ → ℂ → ℝ} {a : ℂ → ℝ}
    (h : WeakLocally D G) (hD : ∀ n K, IsCompact K → MemLp (D n) 2 (volume.restrict K))
    (hB : ∀ K, IsCompact K → ∃ M : ℝ, ∀ n, (∫ z in K, ‖D n z‖^2) ≤ M)
    (hc : ∀ n, Measurable (c n)) (ha : Measurable a) {C : ℝ} (hC : ∀ n z, |c n z| ≤ C)
    (hlim : ∀ᵐ z : ℂ, Tendsto (fun n => c n z) atTop (𝓝 (a z))) :
    WeakLocally (fun n => conjugateGradient (c n) (D n)) (conjugateGradient a G) := by
  intro K hK
  let μ := (volume : Measure ℂ).restrict K
  have hC₀ := (abs_nonneg _).trans (hC 0 0)
  have he : ∀ᵐ z ∂μ, |a z| ≤ C := ae_restrict_of_ae (hlim.mono fun z hz => le_of_tendsto hz.abs (.of_forall fun n => hC n z))
  have hm := memLp_top_of_bound ha.aestronglyMeasurable C he
  refine ⟨hm.smul ((h K hK).1.const_mul Complex.I),?_⟩
  intro g hg
  let f (z : ℂ) := -Complex.I*g z
  have hf : MemLp f 2 μ := hg.const_mul (-Complex.I)
  let F (n : ℕ) (z : ℂ) := c n z • f z
  let V (z : ℂ) := a z • f z
  have hF (n) : MemLp (F n) 2 μ := (memLp_top_of_bound (hc n).aestronglyMeasurable C (.of_forall (hC n))).smul hf
  have hV : MemLp V 2 μ := hm.smul hf
  have hs := tendsto_integral_of_dominated_convergence (μ := μ)
    (F := fun n z => ‖F n z-V z‖^2) (f := fun _ => (0:ℝ)) (fun z => (2*C)^2*‖f z‖^2)
    (fun n => (((hF n).aestronglyMeasurable.sub hV.aestronglyMeasurable).norm.pow 2)) ((hf.integrable_norm_pow (p := 2) (by norm_num)).const_mul _)
    (fun n => by
      filter_upwards [he] with z hz
      have hh := norm_sub_le (F n z) (V z)
      simp only [F,V,norm_smul,Real.norm_eq_abs] at hh
      have hb : ‖F n z-V z‖ ≤ (2*C)*‖f z‖ := by
        nlinarith [mul_le_mul_of_nonneg_right (hC n z) (norm_nonneg (f z)),mul_le_mul_of_nonneg_right hz (norm_nonneg (f z))]
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← mul_pow]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb)
    (by
      filter_upwards [ae_restrict_of_ae (s := K) hlim] with z hz
      simpa only [F,V,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0)] using
        (((hz.smul_const (f z)).sub_const (a z • f z)).norm.pow 2))
  rw [integral_zero] at hs
  have ht := h.pair_strong hK (fun n => hD n K hK) (hB K hK).choose_spec hF hV hs
  have hx (b : ℂ → ℝ) (u : ℂ → ℂ) (z : ℂ) : inner ℝ (conjugateGradient b u z) (g z) =
      inner ℝ (u z) (b z • f z) := by
    rw [conjugateGradient,real_inner_smul_left,real_inner_smul_right,inner_quarterTurn]
  simpa only [hx,F,V] using ht

/-- Uniform local sup bounds and ellipticity bound the disk L² energies of
every gradient; this is the compactness input which does not assume energy
bounds on normalized blowdown fields. -/
theorem local_energy_of_locally_bounded {u : ℕ → ℂ → ℝ} {D : ℕ → ℂ → ℂ} {c : ℕ → ℂ → ℝ}
    {l M : ℝ} (hl : 0 < l) (hM : 0 < M) (hu : ∀ n, WeakSpatialGradient (u n) (D n))
    (hc : ∀ n, ConductiveGradient (c n) (D n)) (hm : ∀ n, Measurable (c n))
    (he : ∀ n z, l ≤ c n z ∧ c n z ≤ M)
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ n z, z ∈ K → |u n z| ≤ C) :
    ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ n, ∫ z in K, ‖D n z‖^2 ≤ C := by
  obtain ⟨B,hBp,hcut⟩ := caccioppoli_shell hl hM
  intro K hK
  obtain ⟨R,hR,hsub⟩ := hK.isBounded.exists_pos_norm_lt
  let A := shell (0:ℂ) R
  have hA := shell_compact (0:ℂ) R
  obtain ⟨C,hC⟩ := hb A hA
  let N := 8*M*(B/R)^2
  refine ⟨N*(volume.real A*C^2)/l,?_⟩
  intro n
  have h := hcut (hu n) (hc n) (hm n) (he n) (0:ℂ) R hR 0
  simp only [sub_zero] at h
  have hi := ((hu n).1 A hA).1.integrable_sq
  have hs := setIntegral_mono_on hi (integrableOn_const hA.measure_lt_top.ne) hA.measurableSet
    (g := fun _ => C^2) (fun z hz => by
      have h' := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans (hC n z hz))).mpr (hC n z hz)
      simpa only [sq_abs] using h')
  rw [setIntegral_const,smul_eq_mul] at hs
  have heq (z : ℂ) : ‖D n z‖^2 = energyDensity (D n) z := by rw [Complex.sq_norm]; simp only [energyDensity,Complex.normSq_apply,pow_two]
  simp_rw [heq]
  apply le_trans (setIntegral_mono_set (local_energy_integrable ((hu n).1 _ (isCompact_closedBall (0:ℂ) R)).2)
    (.of_forall (energyDensity_nonneg _)) (.of_forall (fun z hz => mem_closedBall_zero_iff.mpr (hsub z hz).le)))
  rw [le_div_iff₀ hl,mul_comm _ l]
  exact h.trans (mul_le_mul_of_nonneg_left hs (by positivity))

/-- Locally bounded continuous homogeneous solutions are equicontinuous
and relatively compact in the compact-open topology, uniformly in their
conductivities. -/
theorem elliptic_subsequence {u : ℕ → ℂ → ℝ} {D : ℕ → ℂ → ℂ} {c : ℕ → ℂ → ℝ}
    {l M : ℝ} (hl : 0 < l) (hM : 0 < M) (huc : ∀ n, Continuous (u n))
    (hu : ∀ n, WeakSpatialGradient (u n) (D n)) (hc : ∀ n, ConductiveGradient (c n) (D n))
    (hm : ∀ n, Measurable (c n)) (he : ∀ n z, l ≤ c n z ∧ c n z ≤ M)
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ C : ℝ, ∀ n z, z ∈ K → |u n z| ≤ C) :
    ∃ (s : ℕ → ℕ) (w : ℂ → ℝ), StrictMono s ∧ Continuous w ∧ TendstoLocallyUniformly (u ∘ s) w atTop := by
  obtain ⟨A,hA,α,hα,hrep⟩ := streamHolder hl hM
  have hE := local_energy_of_locally_bounded hl hM hu hc hm he hb
  have heq (n) : continuousRepresentative (u n) = u n := by
    have hh := hrep (hu n) (hc n) (hm n) (he n)
    exact Measure.eq_of_ae_eq hh.2.1 hh.1 (huc n)
  have hequi : Equicontinuous u := by
    intro x
    apply Metric.equicontinuousAt_iff.mpr
    intro ε hε
    obtain ⟨L,hL⟩ := hE (closedBall x 5) (isCompact_closedBall _ _)
    have hlim : Tendsto (fun r : ℝ => A*r^α*Real.sqrt L) (𝓝 0) (𝓝 0) := by
      have h := ((continuous_id.rpow_const (fun _ => Or.inr hα.le)).tendsto (0:ℝ)).const_mul A
      simpa only [Real.zero_rpow hα.ne',mul_zero,zero_mul,id_eq] using h.mul_const (Real.sqrt L)
    obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp (hlim.eventually_lt_const hε)
    refine ⟨min δ 1,lt_min hδ zero_lt_one,?_⟩
    intro y hy n
    have h := (hrep (hu n) (hc n) (hm n) (he n)).2.2.2 x 1 zero_lt_one y
      (mem_closedBall.mpr ((lt_min_iff.mp hy).2.le)) x (mem_closedBall_self zero_le_one)
    rw [heq n] at h
    simp only [mul_one,div_one] at h
    have he (z) : energyDensity (D n) z = ‖D n z‖^2 := by rw [Complex.sq_norm]; simp only [energyDensity,Complex.normSq_apply,pow_two]
    have hn : diskEnergy (D n) x 5 ≤ L := by simpa only [diskEnergy,he] using hL n
    have hb' : (dist y x) ∈ ball (0:ℝ) δ := by simpa only [mem_ball_zero_iff,Real.norm_eq_abs,abs_of_nonneg dist_nonneg] using (lt_min_iff.mp hy).1
    rw [dist_comm,Real.dist_eq]
    exact h.trans_lt (lt_of_le_of_lt (by gcongr) (hd hb'))
  obtain ⟨w,s,hs,h⟩ := locally_uniform_subsequence hequi (fun z => by
    obtain ⟨C,hC⟩ := hb {z} (isCompact_singleton)
    exact ⟨C,fun n => hC n z rfl⟩)
  exact ⟨s,w,hs,h.continuous (.of_forall fun n => huc (s n)),h⟩

end Muskat.Two
