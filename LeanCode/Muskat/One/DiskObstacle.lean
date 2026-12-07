module

public import Muskat.One.PinComparison
public import Muskat.Analysis.EnergySupport

@[expose] public section

/-! # The continuous obstacle on a disk with an optional circular pin -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

/-- Variational and classical representatives of the same disk obstacle.
All bounds and boundary values here are pointwise. -/
structure DiskObstacle (e s : ℝ) (b : RealField) where
  value : ℂ → ℝ
  jet : EnergyPair
  source : RealField
  dirichlet : jet ∈ affineEnergy (pinDomain e) (testJet ⊤ (capLift s))
  minimum : IsMinOn (relaxedObstacleEnergy b) (affineEnergy (pinDomain e) (testJet ⊤ (capLift s))) jet
  agrees : value =ᵐ[volume] jet.1
  continuous : Continuous value
  regular : ContDiffOn ℝ 1 value (pinDomain e)
  bounds : ∀ z, value z ∈ Icc 0 s
  boundary : ∀ z ∉ pinDomain e, value z = capLift s z
  source_bounds : ∀ᵐ z ∂(volume : Measure ℂ), source z ∈ Icc 0 (b z)
  equation : WeakLap (pinDomain e) value source
  positive_source : ∀ᵐ z ∂(volume : Measure ℂ), 0 < value z → source z = b z

theorem exists_diskObstacle {e s : ℝ} (he : e < 0 ∨ 0 < e) (he₁ : e ≤ 1/2) (hs : 0 ≤ s)
    (b : RealField) (hb : ∀ᵐ z ∂(volume : Measure ℂ), b z ∈ Icc 0 1) : Nonempty (DiskObstacle e s b) := by
  classical
  let U := pinDomain e
  let l := capLift s
  obtain ⟨v,u,h,hv,hmin,heq,cu,hval,hh,heqn,hpos⟩ :=
    exists_pinned_obstacle (pinDomain_compact e) (subset_closure (s := (↑U : Set ℂ))) hs l (capLift_range hs) b hb
  let w (z : ℂ) := if z ∈ U then u z else l z
  have H (z : ℂ) (hz : z ∉ U) : w z = l z := if_neg hz
  have hi (z : ℂ) (hz : z ∈ U) : w z = u z := if_pos hz
  have hf : Continuous w := by
    classical
    refine continuous_if' (p := fun z => z ∈ U) ?_ ?_ cu.continuousOn l.continuous.continuousOn
    · intro z hz
      have hn := (U.isOpen.frontier_eq ▸ hz : z ∈ closure (↑U : Set ℂ) \ ↑U).2
      change Tendsto u (𝓝[(↑U : Set ℂ)] z) (𝓝 (w z))
      rw [H z hn]
      rcases pinDomain_frontier hz with hz₀ | hzR
      · have hep : 0 < e := he.elim (fun h => False.elim ((hz₀.symm ▸ h).not_ge (norm_nonneg z))) id
        have hlog := pinned_log_upper hep he₁ hv heq cu.continuousOn heqn ((Lp.coeFn_nonneg h).mp (hh.mono fun _ hy => hy.1))
        rw [show l z = 0 from capLift_inner s (hz₀ ▸ he₁)]
        apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := u) (g := fun _ : ℂ => (0:ℝ))
          (h := fun w : ℂ => s/(Real.log (5/2)-Real.log e)*(Real.log ‖w‖-Real.log e))
          tendsto_const_nhds _ _ _
        · let L (w : ℂ) := s/(Real.log (5/2)-Real.log e)*(Real.log ‖w‖-Real.log e)
          have hc : ContinuousAt L z := (continuousAt_const (y := s/(Real.log (5/2)-Real.log e))).mul
            ((continuous_norm.continuousAt.log (show ‖z‖ ≠ 0 from hz₀ ▸ hep.ne')).sub_const (Real.log e))
          have hL : L z = 0 := by simp [L,hz₀]
          change Tendsto L _ (𝓝 0)
          rw [← hL]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
        · exact eventually_of_mem self_mem_nhdsWithin (fun w hw => (hval w hw).1)
        · exact eventually_of_mem self_mem_nhdsWithin hlog
      · have hq := pinned_quadratic_lower hs he₁ hv heq cu.continuousOn heqn
          ((hh.and hb).mono fun _ hy => hy.1.2.trans hy.2.2)
        rw [show l z = s from capLift_outer s hzR]
        have hqz : capQuadratic s z = s := by rw [capQuadratic_norm,hzR,sub_self,mul_zero,add_zero]
        have hlim : Tendsto (capQuadratic s) (𝓝[(↑U : Set ℂ)] z) (𝓝 s) := by
          simpa only [hqz] using ((capQuadratic_smooth s).continuous.continuousAt (x := z)).tendsto.mono_left
            (nhdsWithin_le_nhds (s := (↑U : Set ℂ)))
        exact tendsto_of_tendsto_of_tendsto_of_le_of_le'
          hlim
          tendsto_const_nhds (eventually_of_mem self_mem_nhdsWithin hq)
          (eventually_of_mem self_mem_nhdsWithin (fun w hw => (hval w hw).2))
    · intro z hz
      change Tendsto l (𝓝[(↑U : Set ℂ)ᶜ] z) (𝓝 (w z))
      rw [H z ((U.isOpen.frontier_eq ▸ hz : z ∈ closure (↑U : Set ℂ) \ ↑U).2)]
      exact l.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have ha : w =ᵐ[volume] v.1 := by
    have hl : ⇑(testJet ⊤ l).1 =ᵐ[volume] l := (l.continuous.memLp_of_hasCompactSupport l.hasCompactSupport).coeFn_toLp
    filter_upwards [dirichletSpace_zero_outside hv,Lp.coeFn_sub v.1 (testJet ⊤ l).1,hl,heq]
      with z h₁ h₂ h₃ h₄
    by_cases hz : z ∈ U
    · exact (hi z hz).trans h₄
    · have h₅ := h₁ hz
      change (v.1-(testJet ⊤ l).1) z = 0 at h₅
      change (v.1-(testJet ⊤ l).1) z = v.1 z-(testJet ⊤ l).1 z at h₂
      rw [h₂,h₃] at h₅
      exact (H z hz).trans (sub_eq_zero.mp h₅).symm
  refine ⟨⟨w,v,h,hv,hmin,ha,hf,cu.congr hi,?_,H,hh,?_,?_⟩⟩
  · intro z
    by_cases hz : z ∈ U
    · exact hi z hz ▸ hval z hz
    · exact H z hz ▸ capLift_range hs z
  · intro φ hφ
    rw [← heqn φ hφ]
    exact setIntegral_congr_fun U.isOpen.measurableSet (fun z hz => by rw [hi z hz])
  · filter_upwards [ha,heq,hpos] with z h₁ h₂ h₃ using h₁.symm ▸ h₂ ▸ h₃

end Muskat.Proof
