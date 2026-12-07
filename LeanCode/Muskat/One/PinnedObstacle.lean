module

public import Muskat.Analysis.EnergySpace

@[expose] public section

/-! # The Dirichlet energy minimizer in the pinned and unpinned domains -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Muskat.Proof

/-- A fixed boundary lift, perturbed by zero-trace functions with nonnegative
total value. The open set may be a disk with the pin removed. -/
def admissibleEnergy (U : Opens ℂ) (lift : EnergyPair) : Set EnergyPair :=
  {v | v - lift ∈ dirichletSpace U ∧ 0 ≤ v.1}

theorem isClosed_admissibleEnergy (U : Opens ℂ) (lift : EnergyPair) :
    IsClosed (admissibleEnergy U lift) := by
  have hc : IsClosed {v : EnergyPair | (0 : Lp ℝ 2 (volume : Measure ℂ)) ≤ v.1} :=
    isClosed_le (continuous_const (y := (0 : Lp ℝ 2 (volume : Measure ℂ))))
      (continuous_fst : Continuous (fun v : EnergyPair => v.1))
  exact (((testJetLinear U).range.isClosed_topologicalClosure).preimage
    (continuous_id.sub continuous_const)).inter hc

theorem convex_admissibleEnergy (U : Opens ℂ) (lift : EnergyPair) :
    Convex ℝ (admissibleEnergy U lift) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  constructor
  · have he : a • x + b • y - lift = a • (x-lift) + b • (y-lift) := by
      calc
        _ = a • x + b • y - (a+b) • lift := by rw [hab,one_smul]
        _ = _ := by simp only [add_smul,smul_sub]; abel
    rw [he]
    exact (dirichletSpace U).add_mem ((dirichletSpace U).smul_mem _ hx₁) ((dirichletSpace U).smul_mem _ hy₁)
  · change 0 ≤ a • x.1 + b • y.1
    have pos (c : ℝ) (hc : 0 ≤ c) (v : Lp ℝ 2 (volume : Measure ℂ)) (hv : 0 ≤ v) : 0 ≤ c • v := by
      apply (Lp.coeFn_nonneg _).mp
      filter_upwards [Lp.coeFn_smul c v, (Lp.coeFn_nonneg _).mpr hv] with z hz hpos
      change 0 ≤ (c • v) z
      rw [hz]
      exact mul_nonneg hc hpos
    exact add_nonneg (pos a ha _ hx₂) (pos b hb _ hy₂)

theorem energy_dist_bound {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B) (hUB : ↑U ⊆ B)
    (lift : EnergyPair) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ admissibleEnergy U lift, ∀ y ∈ admissibleEnergy U lift,
      dist x y ≤ C * ‖x.2-y.2‖ := by
  obtain ⟨C,hC,hp⟩ := poincare_dirichletSpace hB hUB
  refine ⟨C+1,by linarith,?_⟩
  intro x hx y hy
  have hd : x-y ∈ dirichletSpace U := by
    simpa only [sub_sub_sub_cancel_right] using (dirichletSpace U).sub_mem hx.1 hy.1
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  have h := hp _ hd
  change ‖x.1 - y.1‖ ≤ C * ‖x.2 - y.2‖ at h
  exact max_le (by nlinarith [norm_nonneg (x.2-y.2)]) (by nlinarith [mul_nonneg hC (norm_nonneg (x.2-y.2))])

/-- The same midpoint argument applies on every closed convex part of the affine
Dirichlet class, including the full affine class for relaxed obstacle energies. -/
theorem existsUnique_energy_minimizer_on {U : Opens ℂ} {B : Set ℂ}
    (hB : IsCompact B) (hUB : ↑U ⊆ B) {lift : EnergyPair} {K : Set EnergyPair}
    (hK : IsClosed K) (hne : K.Nonempty) (hKconv : Convex ℝ K)
    (hclass : ∀ x ∈ K, x-lift ∈ dirichletSpace U)
    (P : EnergyPair → ℝ) (hc : ContinuousOn P K) (hconv : ConvexOn ℝ K P)
    (hb : BddBelow (P '' K)) :
    ∃! v, v ∈ K ∧ IsMinOn (fun w : EnergyPair => ‖w.2‖^2 / 2 + P w) K v := by
  obtain ⟨C₀,hC₀,hp⟩ := poincare_dirichletSpace hB hUB
  let C := C₀+1
  have hC : 0 < C := by dsimp [C]; linarith
  have hbound (x) (hx : x ∈ K) (y) (hy : y ∈ K) : dist x y ≤ C * ‖x.2-y.2‖ := by
    have hd : x-y ∈ dirichletSpace U := by
      simpa only [sub_sub_sub_cancel_right] using (dirichletSpace U).sub_mem (hclass _ hx) (hclass _ hy)
    have h := hp _ hd
    change ‖x.1 - y.1‖ ≤ C₀ * ‖x.2 - y.2‖ at h
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    dsimp [C]
    exact max_le (by nlinarith [norm_nonneg (x.2-y.2)]) (by nlinarith [mul_nonneg hC₀ (norm_nonneg (x.2-y.2))])
  obtain ⟨l,hl⟩ := hb
  refine existsUnique_minimum_of_midpoint hK hne
    (((continuous_snd.norm.pow 2).div_const 2).continuousOn.add hc) ?_ (c := 1/(8*C^2))
    (by positivity) ?_
  · refine ⟨l,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact (hl (mem_image_of_mem P hx)).trans (le_add_of_nonneg_left (by positivity))
  intro x hx y hy
  let m := (1/2:ℝ) • x + (1/2:ℝ) • y
  have hhalf : (1/2:ℝ)+(1/2:ℝ)=1 := by norm_num
  have hm := hKconv hx hy (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) hhalf
  refine ⟨m,hm,?_⟩
  have hv : P m ≤ (1/2:ℝ) * P x + (1/2:ℝ) * P y :=
    hconv.2 hx hy (show 0 ≤ (1/2:ℝ) by norm_num) (show 0 ≤ (1/2:ℝ) by norm_num) hhalf
  have hm₂ : m.2 = (1/2:ℝ) • (x.2+y.2) := (smul_add ..).symm
  have hpar := parallelogram_law_with_norm ℝ x.2 y.2
  have hnorm : ‖m.2‖ ^ 2 = (‖x.2‖^2+‖y.2‖^2)/2 - ‖x.2-y.2‖^2/4 := by
    rw [hm₂,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
    linarith only [hpar]
  have hdist := hbound x hx y hy
  have hdist' := (sq_le_sq₀ dist_nonneg (mul_nonneg hC.le (norm_nonneg _))).mpr hdist
  have hpen : 1/(8*C^2)*dist x y^2 ≤ ‖x.2-y.2‖^2/8 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith only [hdist']
  change ‖m.2‖^2/2 + P m ≤ _
  rw [hnorm]
  linarith only [hv,hpen]

/-- Existence and uniqueness persists for any continuous convex potential
term bounded below on the obstacle class. This also covers regularized sources. -/
theorem existsUnique_energy_minimizer {U : Opens ℂ} {B : Set ℂ}
    (hB : IsCompact B) (hUB : ↑U ⊆ B) (lift : EnergyPair) (hlift : 0 ≤ lift.1)
    (P : EnergyPair → ℝ) (hc : ContinuousOn P (admissibleEnergy U lift))
    (hconv : ConvexOn ℝ (admissibleEnergy U lift) P)
    (hb : BddBelow (P '' admissibleEnergy U lift)) :
    ∃! v, v ∈ admissibleEnergy U lift ∧
      IsMinOn (fun w : EnergyPair => ‖w.2‖^2 / 2 + P w) (admissibleEnergy U lift) v := by
  exact existsUnique_energy_minimizer_on hB hUB (isClosed_admissibleEnergy U lift)
    ⟨lift, by exact ⟨by simp,hlift⟩⟩ (convex_admissibleEnergy U lift)
    (fun _ hx => hx.1) P hc hconv hb

/-- Energy with physical source b, represented as an L² density on its
bounded support. -/
def obstacleEnergy (b : Lp ℝ 2 (volume : Measure ℂ)) (w : EnergyPair) : ℝ :=
  ‖w.2‖^2/2 + inner ℝ b w.1

theorem existsUnique_obstacle_minimizer {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B)
    (hUB : ↑U ⊆ B) (lift : EnergyPair) (hlift : 0 ≤ lift.1)
    (b : Lp ℝ 2 (volume : Measure ℂ)) (hb : 0 ≤ b) :
    ∃! v, v ∈ admissibleEnergy U lift ∧ IsMinOn (obstacleEnergy b) (admissibleEnergy U lift) v := by
  apply existsUnique_energy_minimizer hB hUB lift hlift (fun v => inner ℝ b v.1)
  · exact (continuous_const.inner continuous_fst).continuousOn
  · refine ⟨convex_admissibleEnergy U lift,?_⟩
    intro x hx y hy a c ha hc hac
    change inner ℝ b (a • x.1+c • y.1) ≤ a * inner ℝ b x.1 + c * inner ℝ b y.1
    simp [inner_add_right, real_inner_smul_right]
  · refine ⟨0,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    change 0 ≤ inner ℝ b x.1
    rw [MeasureTheory.L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [(Lp.coeFn_nonneg b).mpr hb,(Lp.coeFn_nonneg x.1).mpr hx.2] with z h₁ h₂
    simpa using mul_nonneg h₂ h₁

end Muskat.Proof
