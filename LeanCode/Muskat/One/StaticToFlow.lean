module

public import Muskat.One.BarrierComparison
public import Muskat.One.ContactEstimate
public import Muskat.One.InteriorDistortion
public import Muskat.One.PinnedCap
public import Muskat.One.ScaledChartDomain

@[expose] public section

/-! # From the normalized static estimate to the dynamical contact certificate -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof

namespace CornerChart
variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def scaledFluid (y : ℝ) := below (rescaleGraph g (C.F 0) (C.rayRadius y))

theorem scaledFluid_open (hg : Continuous g) (y : ℝ) : IsOpen (C.scaledFluid y) := by
  apply isOpen_below
  unfold rescaleGraph
  exact ((hg.comp (continuous_const.add (continuous_const.mul continuous_id))).sub continuous_const).div_const _

/-- A load multiplied by the dimensionless inverse-square integral is the
quantity entering the static comparison at a normalized ray level. -/
def normalizedIntegral (y : ℝ) := (C.rayRadius y)^2/y * (scaleIntegral C.F (apex g x₀) (2*y)).toReal

end CornerChart

/-- Uniform result for the unpinned auxiliary disk. The outer boundary
and the completion are fixed at every normalized scale. -/
structure ScaledStaticEstimate {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) (hg : Continuous g) where
  scale : ℝ
  threshold : ℝ
  fraction : ℝ
  coefficient : ℝ
  scale_pos : 0 < scale
  threshold_pos : 0 < threshold
  fraction_pos : 0 < fraction
  coefficient_pos : 0 < coefficient
  barrier : ∀ {y : ℝ}, 0 < y → y ≤ scale → scaleIntegral C.F (apex g x₀) (2*y) < ⊤ →
    ∀ {s : ℝ}, 0 ≤ s → s*C.normalizedIntegral y ≤ threshold →
    let D := capCompletion (C.scaledFluid y) (2*(1/16:ℝ))
    ∃ V : DiskObstacle (-1) s (capSource D (capCompletion_open (C.scaledFluid_open hg y) _).measurableSet),
      V.value 0 = 0 ∧ ∀ z ∈ Ioc 0 fraction,
        V.value (C.scaledMap y (-(z:ℂ)*Complex.I)) ≤ coefficient*s*z

theorem ScaledStaticEstimate.contactEstimate {S : OneFluid} {x₀ mL mR : ℝ}
    (C : CornerChart (S.f 0) x₀) (hs : InitialSides (S.f 0) x₀ mL mR)
    {hg : Continuous (S.f 0)} (E : ScaledStaticEstimate C hg) : Nonempty (ContactEstimate S x₀ C.F) := by
  obtain ⟨B,hB,Y,hY,H⟩ := C.disk_witness_bound hs
  obtain ⟨r,hr,hgeo⟩ := C.uniform_chart_images hg hs
  obtain ⟨a,ha,_,himg⟩ := hgeo (1/2) (by norm_num)
  obtain ⟨κ,hκ,hfloor⟩ := diskObstacle_cap_floor (ρ := 1/16) (by norm_num) (by norm_num)
  let ε := E.threshold*κ/B
  let L := E.coefficient*B/κ
  have hε : 0 < ε := div_pos (mul_pos E.threshold_pos hκ) hB
  have hL : 0 < L := div_pos (mul_pos E.coefficient_pos hB) hκ
  refine ⟨⟨ε,min E.scale (min Y r),min E.fraction a,L,hε,lt_min E.scale_pos (lt_min hY hr),
    lt_min E.fraction_pos ha,hL,?_⟩⟩
  intro t ht y hy I hi hload
  rcases ht.eq_or_lt with rfl | ht
  · simp [rayLoad,potential]
  let R := C.rayRadius y
  let c := apex (S.f 0) x₀
  let W := witness S t
  let X := pressureRay C.F y
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.1.ne'] : -(y:ℂ)*Complex.I ≠ 0)))
  let s := B*W X/(κ*R^2)
  have hs₀ : 0 ≤ s := div_nonneg (mul_nonneg hB.le (witness_nonneg S t _)) (mul_nonneg hκ.le (sq_nonneg _))
  have hsE : s*C.normalizedIntegral y ≤ E.threshold := by
    unfold rayLoad at hload
    rw [← witness_eq_potential S ht.le] at hload
    change W X/y * I.toReal ≤ E.threshold*κ/B at hload
    exact (by
      change B*W X/(κ*R^2) * (R^2/y*I.toReal) ≤ E.threshold
      field_simp [hκ.ne',hR.ne',hy.1.ne'] at ⊢
      field_simp [hB.ne',hy.1.ne'] at hload
      simpa only [mul_assoc,mul_left_comm,mul_comm] using hload)
  obtain ⟨V,hV0,hVray⟩ := E.barrier hy.1 (hy.2.trans (min_le_left ..)) hi hs₀ hsE
  have comp : ∀ z ∈ ball (0:ℂ) 1, rescaleField W c R z ≤ V.value z := by
    apply rescaled_flow_comparison S ht hR c (capCompletion_open (C.scaledFluid_open hg y) _).measurableSet
      (hbelow := ?_) V
    · intro z hz
      have hh := H hy.1 (hy.2.trans ((min_le_right ..).trans (min_le_left ..))) ht.le (scalePoint c R z) (by
        rw [mem_closedBall_iff_norm,show scalePoint c R z-c=R • z by dsimp [scalePoint]; abel,
          norm_smul,Real.norm_eq_abs,abs_of_pos hR,mem_sphere_zero_iff_norm.mp hz,mul_one])
      have hf := hfloor (C.scaledFluid_open hg y) (by norm_num : (-1:ℝ) ≤ 2*(1/16)) V z hz
      apply le_trans _ hf
      change W (scalePoint c R z)/R^2 ≤ s*κ
      dsimp [s]
      field_simp [hR.ne',hκ.ne']
      nlinarith only [hh]
    · change below (rescaleGraph _ (apex (S.f 0) x₀) R) ⊆ _
      rw [← C.tip]; exact subset_capCompletion _ _
  constructor
  · have H0 := comp 0 (mem_ball_self zero_lt_one)
    rw [hV0] at H0
    change witness S t c = 0
    apply le_antisymm _ (witness_nonneg S t c)
    have H₀ : W c/R^2 ≤ 0 := by simpa [rescaleField,scalePoint] using H0
    simpa using (div_le_iff₀ (sq_pos_of_pos hR)).mp H₀
  · intro z hz
    let q := z/y
    have hq : 0 < q := div_pos hz.1 hy.1
    have hqe : q ≤ min E.fraction a := (div_le_iff₀ hy.1).mpr hz.2
    let Z := C.scaledMap y (-(q:ℂ)*Complex.I)
    have hZ := himg hy.1 (hy.2.trans ((min_le_right ..).trans (min_le_right ..))) (-(q:ℂ)*Complex.I)
      (by simp [hq.le]) (by simp [abs_of_pos hq]; linarith [hqe.trans (min_le_right ..)])
    have hZ' : Z ∈ ball (0:ℂ) 1 := mem_ball_zero_iff.mpr (hZ.trans (by norm_num))
    have hz' := (comp Z hZ').trans (hVray q ⟨hq,hqe.trans (min_le_left ..)⟩)
    have hcoord : scalePoint c R Z = pressureRay C.F z := by
      rw [show c=C.F 0 from C.tip.symm]
      change scalePoint (C.F 0) (C.rayRadius y) (C.scaledMap y _) = _
      rw [C.scalePoint_scaledMap hy.1]
      apply congrArg C.F
      dsimp [q,pressureRay]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hy.1.ne']
    change W (scalePoint c R Z)/R^2 ≤ E.coefficient*s*q at hz'
    rw [hcoord] at hz'
    unfold rayLoad; rw [← witness_eq_potential S ht.le,← witness_eq_potential S ht.le]
    change W (pressureRay C.F z)/z ≤ L*(W X/y)
    rw [div_le_iff₀ hz.1]
    have H' := (div_le_iff₀ (sq_pos_of_pos hR)).mp hz'
    exact H'.trans_eq (by dsimp [L,s,q]; field_simp [hκ.ne',hR.ne',hy.1.ne'])

end Muskat.Proof
