module

public import Mathlib

@[expose] public section

/-! Oscillation of a plane coordinate on a closed disk, with all parameters variable. -/

noncomputable section

open Set Metric Filter Function
open scoped Topology

namespace Muskat.Two

def coordinateAmplitude (Φ : ℂ → ℂ) (z : ℂ) (r : ℝ) :=
  sSup ((fun w => ‖Φ w-Φ z‖) '' closedBall z (max r 0))

theorem coordinateAmplitude_bound {Φ : ℂ → ℂ} (h : Continuous Φ) {z w : ℂ} {r : ℝ}
    (hw : w ∈ closedBall z (max r 0)) : ‖Φ w-Φ z‖ ≤ coordinateAmplitude Φ z r :=
  le_csSup (((isCompact_closedBall _ _).image (h.sub continuous_const).norm).bddAbove) ⟨w,hw,rfl⟩

theorem coordinateAmplitude_attained {Φ : ℂ → ℂ} (h : Continuous Φ) (z : ℂ) (r : ℝ) :
    ∃ w ∈ closedBall z (max r 0), ‖Φ w-Φ z‖ = coordinateAmplitude Φ z r := by
  let K := closedBall z (max r 0)
  have hc : Continuous (fun w : ℂ => ‖Φ w-Φ z‖) := (h.sub continuous_const).norm
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨u,hu,hm⟩ := hK.exists_isMaxOn (show K.Nonempty from ⟨z,mem_closedBall_self (le_max_right ..)⟩) hc.continuousOn
  refine ⟨u,hu,le_antisymm (coordinateAmplitude_bound h hu) ?_⟩
  apply csSup_le (s := (fun w => ‖Φ w-Φ z‖) '' K) ⟨_,u,hu,rfl⟩
  rintro _ ⟨v,hv,rfl⟩; exact hm hv

theorem coordinateAmplitude_nonneg {Φ : ℂ → ℂ} (h : Continuous Φ) (z : ℂ) (r : ℝ) :
    0 ≤ coordinateAmplitude Φ z r := (norm_nonneg _).trans (coordinateAmplitude_bound h (mem_closedBall_self (le_max_right r 0)))

theorem coordinateAmplitude_mono {Φ : ℂ → ℂ} (h : Continuous Φ) (z : ℂ) : Monotone (coordinateAmplitude Φ z) := by
  intro r R hr
  obtain ⟨w,hw,heq⟩ := coordinateAmplitude_attained h z r
  exact heq ▸ coordinateAmplitude_bound h (closedBall_subset_closedBall (max_le_max_right _ hr) hw)

theorem coordinateAmplitude_pos {Φ : ℂ → ℂ} (h : Continuous Φ) (hinj : Injective Φ) (z : ℂ) {r : ℝ} (hr : 0 < r) :
    0 < coordinateAmplitude Φ z r := by
  let w := z+(r:ℂ)
  have hw : w ∈ closedBall z (max r 0) := by
    rw [mem_closedBall_iff_norm]; simp [w,abs_of_pos hr,hr.le]
  have hw' : w ≠ z := by dsimp [w]; simp [hr.ne']
  exact (norm_pos_iff.mpr (sub_ne_zero.mpr (hinj.ne hw'))).trans_le (coordinateAmplitude_bound h hw)

/-- Joint continuity, including radius zero, follows by taking the norm of the
continuous family of increments parametrized by a fixed compact unit disk. -/
theorem coordinateAmplitude_continuous {T : Type*} [TopologicalSpace T] {Φ : T → ℂ → ℂ}
    (hΦ : Continuous (uncurry Φ)) {c : T → ℂ} (hc : Continuous c) {r : T → ℝ} (hr : Continuous r) :
    Continuous (fun t => coordinateAmplitude (Φ t) (c t) (r t)) := by
  let U := closedBall (0:ℂ) 1
  letI : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let a (t : T) := max (r t) 0
  have ha : Continuous a := hr.max continuous_const
  let p (v : T × U) := c v.1 + (a v.1 : ℂ)*(v.2:ℂ)
  have hp : Continuous p := (hc.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp (ha.comp continuous_fst)).mul (continuous_subtype_val.comp continuous_snd))
  let F : C(T × U,ℂ) := ⟨fun u => Φ u.1 (p u)-Φ u.1 (c u.1),
    (hΦ.comp (continuous_fst.prodMk hp)).sub (hΦ.comp (continuous_fst.prodMk (hc.comp continuous_fst)))⟩
  apply F.curry.continuous.norm.congr
  intro t
  have hφ : Continuous (Φ t) := hΦ.comp (continuous_const.prodMk continuous_id)
  have hapt : 0 ≤ a t := le_max_right .. 
  apply le_antisymm
  · apply (ContinuousMap.norm_le _ (coordinateAmplitude_nonneg hφ ..)).mpr
    intro w
    have H := mem_closedBall_zero_iff.mp w.property
    apply coordinateAmplitude_bound hφ
    rw [mem_closedBall_iff_norm]
    change ‖c t+(a t:ℂ)*(w:ℂ)-c t‖ ≤ a t
    rw [add_sub_cancel_left,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hapt]
    exact mul_le_of_le_one_right hapt H
  · obtain ⟨w,hw,he⟩ := coordinateAmplitude_attained hφ (c t) (r t)
    rw [←he]
    rcases hapt.eq_or_lt with hzero | hpos
    · have hEq : a t = 0 := hzero.symm
      change w ∈ closedBall (c t) (a t) at hw
      rw [hEq,closedBall_zero,mem_singleton_iff] at hw
      rw [hw,sub_self,norm_zero]; exact norm_nonneg _
    · let u := (w-c t)/(a t:ℂ)
      have hu : u ∈ U := by
        rw [mem_closedBall_zero_iff,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,div_le_one hpos]
        exact mem_closedBall_iff_norm.mp hw
      have HE : p (t,⟨u,hu⟩) = w := by
        dsimp [p,u]; rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]; abel
      have HB := (F.curry t).norm_coe_le_norm ⟨u,hu⟩
      change ‖Φ t (p (t,⟨u,hu⟩))-Φ t (c t)‖ ≤ _ at HB
      rwa [HE] at HB

end Muskat.Two
