module

public import Muskat.One.ObstacleSource

@[expose] public section

/-! # Energy excess controls distance to the obstacle minimizer -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff
namespace Muskat.Proof

theorem relaxedObstacleEnergy_continuous (b : RealField) : Continuous (relaxedObstacleEnergy b) :=
  ((continuous_snd.norm.pow 2).div_const 2).add
    (continuous_const.inner (Lp.continuous_posPart.comp continuous_fst))

theorem relaxed_energy_excess {U : Opens ℂ} {l v w : EnergyPair} {b : RealField}
    (hb : 0 ≤ b) (hv : v ∈ affineEnergy U l)
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v) (hw : w ∈ affineEnergy U l) :
    ‖w.2-v.2‖^2 / 2 ≤ relaxedObstacleEnergy b w - relaxedObstacleEnergy b v := by
  obtain ⟨h,hn,hb',hs,hd⟩ := relaxed_source hb hv hmin
  have hh : w-v ∈ dirichletSpace U := by
    simpa only [sub_sub_sub_cancel_right] using (dirichletSpace U).sub_mem hw hv
  have hD := hd (w-v) hh
  change inner ℝ h (w.1-v.1) = -inner ℝ v.2 (w.2-v.2) at hD
  rw [inner_sub_right,inner_sub_right,real_inner_self_eq_norm_sq] at hD
  have hle : w.1 ≤ Lp.posPart w.1 := by
    apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_posPart w.1] with z hz
    exact hz ▸ le_max_left _ _
  have h₁ := lp_inner_mono hn hle
  have h₂ := lp_inner_mono (lp_posPart_nonneg w.1) hb'
  rw [real_inner_comm h (Lp.posPart w.1),real_inner_comm b (Lp.posPart w.1)] at h₂
  rw [hs] at hD
  unfold relaxedObstacleEnergy
  rw [norm_sub_sq_real,real_inner_comm v.2 w.2]
  linarith

theorem minimizing_sequence_tendsto {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B)
    (hUB : ↑U ⊆ B) {l v : EnergyPair} {b : RealField} (hb : 0 ≤ b)
    (hv : v ∈ affineEnergy U l) (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v)
    {w : ℕ → EnergyPair} (hw : ∀ n, w n ∈ affineEnergy U l)
    (he : Tendsto (fun n => relaxedObstacleEnergy b (w n)) atTop (𝓝 (relaxedObstacleEnergy b v))) :
    Tendsto w atTop (𝓝 v) := by
  obtain ⟨C,hC,hp⟩ := poincare_dirichletSpace hB hUB
  have H (n : ℕ) := relaxed_energy_excess hb hv hmin (hw n)
  have he' : Tendsto (fun n => 2 * (relaxedObstacleEnergy b (w n)-relaxedObstacleEnergy b v))
      atTop (𝓝 0) := by simpa using (he.sub_const (relaxedObstacleEnergy b v)).const_mul 2
  have hg : Tendsto (fun n => ‖(w n).2-v.2‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _) (g := fun n => Real.sqrt (2*(relaxedObstacleEnergy b (w n)-relaxedObstacleEnergy b v)))
    · intro n
      apply Real.le_sqrt_of_sq_le
      linarith [H n]
    · simpa only [Real.sqrt_zero,Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp he'
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (fun _ => dist_nonneg) (g := fun n => (C+1)*‖(w n).2-v.2‖)
  · intro n
    have hh : w n-v ∈ dirichletSpace U := by
      simpa only [sub_sub_sub_cancel_right] using (dirichletSpace U).sub_mem (hw n) hv
    have h := hp _ hh
    change ‖(w n).1-v.1‖ ≤ C*‖(w n).2-v.2‖ at h
    rw [Prod.dist_eq,dist_eq_norm,dist_eq_norm]
    exact max_le (by nlinarith [norm_nonneg ((w n).2-v.2)]) (by nlinarith [mul_nonneg hC (norm_nonneg ((w n).2-v.2))])
  · simpa using hg.const_mul (C+1)

end Muskat.Proof
