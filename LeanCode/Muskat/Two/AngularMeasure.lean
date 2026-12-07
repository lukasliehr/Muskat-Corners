module

public import Muskat.Two.AngularDegrees
public import Muskat.Two.AngularSystem

@[expose] public section

/-! # The angular weights on a parametrized pair of arcs -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric unitInterval Real
open scoped ENNReal NNReal Topology BoundedContinuousFunction Interval

namespace Muskat.Two

/-- Two positive constant densities on consecutive subintervals. -/
structure ArcWeight where
  split : I
  left : ℝ≥0
  right : ℝ≥0
  left_pos : 0 < left
  right_pos : 0 < right

namespace ArcWeight

def measure (w : ArcWeight) : Measure I :=
  w.left • volume.restrict (Iic w.split) + w.right • volume.restrict (Ioi w.split)

instance (w : ArcWeight) : IsFiniteMeasure w.measure := by unfold measure;infer_instance
instance (w : ArcWeight) : NullSingletonClass w.measure := ⟨fun x => by simp [measure,Measure.add_apply,Measure.smul_apply]⟩

instance (w : ArcWeight) : w.measure.IsOpenPosMeasure where
  open_pos U ho hu := by
    obtain ⟨a,b,hab,hs⟩ := ho.exists_Ioo_subset hu
    have H : 0 < volume U := (show 0 < volume (Ioo a b) by
      rw [unitInterval.volume_Ioo,ENNReal.ofReal_pos];exact sub_pos.mpr hab).trans_le (measure_mono hs)
    intro h
    change (w.left • volume.restrict (Iic w.split) + w.right • volume.restrict (Ioi w.split)) U=0 at h
    simp only [Measure.add_apply,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,add_eq_zero,
      mul_eq_zero,ENNReal.coe_eq_zero,w.left_pos.ne',w.right_pos.ne',false_or] at h
    have he := Measure.restrict_add_restrict_compl (s := Iic w.split) (μ := (volume:Measure I)) measurableSet_Iic
    rw [compl_Iic] at he
    have hd := congrArg (fun m : Measure I => m U) he
    rw [Measure.add_apply,h.1,h.2,add_zero] at hd
    exact H.ne' hd.symm

def lift (f : C(I,ℝ)) (x : ℝ) : ℝ := f (Set.projIcc 0 1 zero_le_one x)

theorem lift_continuous (f : C(I,ℝ)) : Continuous (lift f) := f.continuous.comp continuous_projIcc
@[simp] theorem lift_coe (f : C(I,ℝ)) (x : I) : lift f x = f x := by simp [lift]

theorem sub_integral {f : I → ℝ} {μ : Measure I} (hf : Integrable f μ) {x y : I} (h : x ≤ y) :
    (∫ t in Iic y, f t ∂μ) - (∫ t in Iic x, f t ∂μ) = ∫ t in Ioc x y, f t ∂μ := by
  have H := setIntegral_sdiff (μ := μ) measurableSet_Iic hf.integrableOn (Iic_subset_Iic.mpr h)
  rw [show Iic y \ Iic x = Ioc x y by ext t; simp [and_comm] ] at H
  exact H.symm

/-- The volume integral on the subtype agrees with the real interval integral. -/
theorem integral_Ioc_volume (f : C(I,ℝ)) {x y : I} (h : x ≤ y) :
    ∫ t in Ioc x y, f t = ∫ t in (x:ℝ)..y, lift f t := by
  have H := unitInterval.measurePreserving_coe.setIntegral_preimage_emb unitInterval.measurableEmbedding_coe
    (lift f) (Ioc (x:ℝ) (y:ℝ))
  have hs : Ioc (x:ℝ) (y:ℝ) ⊆ I := fun t ht => ⟨x.2.1.trans ht.1.le,ht.2.trans y.2.2⟩
  rw [Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr hs] at H
  rw [intervalIntegral.integral_of_le h]
  have hp : ((↑) : I → ℝ) ⁻¹' Ioc (x:ℝ) (y:ℝ) = Ioc x y := rfl
  rw [hp] at H
  simpa only [lift_coe] using H

theorem measure_restrict_left (w : ArcWeight) {x y : I} (h : y ≤ w.split) :
    w.measure.restrict (Ioc x y) = w.left • volume.restrict (Ioc x y) := by
  have h₁ : Ioc x y ⊆ Iic w.split := fun _ hz => hz.2.trans h
  have h₂ : Ioc x y ∩ Ioi w.split = ∅ := disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr (fun z hz h' => (show w.split < z from h').not_ge (h₁ hz)))
  simp [measure,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr h₁,h₂]

theorem measure_restrict_right (w : ArcWeight) {x y : I} (h : w.split ≤ x) :
    w.measure.restrict (Ioc x y) = w.right • volume.restrict (Ioc x y) := by
  have h₁ : Ioc x y ⊆ Ioi w.split := fun _ hz => h.trans_lt hz.1
  have h₂ : Ioc x y ∩ Iic w.split = ∅ := disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr (fun z hz h' => (show w.split < z from h₁ hz).not_ge h'))
  simp [measure,Measure.restrict_add,Measure.restrict_smul,Measure.restrict_restrict measurableSet_Ioc,inter_eq_left.mpr h₁,h₂]

theorem primitive_increment (w : ArcWeight) (f : C(I,ℝ)) {x y : I} (h : x ≤ y) {m : ℝ≥0}
    (hm : w.measure.restrict (Ioc x y) = m • volume.restrict (Ioc x y)) :
    (∫ t in Iic y,f t ∂w.measure)-(∫ t in Iic x,f t ∂w.measure) =
      (m:ℝ)*∫ t in (x:ℝ)..y,lift f t := by
  have hi : Integrable f w.measure := f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [sub_integral hi h,hm,integral_smul_nnreal_measure,integral_Ioc_volume f h];rfl

end ArcWeight

namespace AngularCone
variable (C : AngularCone)

def splitPoint : I := ⟨C.lowerAngle/π, (div_pos C.angle_pos pi_pos).le,
  (div_le_one pi_pos).mpr (by linarith [C.angle_lt,pi_pos])⟩

def weights (dual : Bool) : ArcWeight where
  split := C.splitPoint
  left := ⟨2*π*(if dual then C.lower⁻¹ else C.lower),by cases dual <;> simp <;> positivity [C.lower_pos]⟩
  right := ⟨2*π*(if dual then C.upper⁻¹ else C.upper),by cases dual <;> simp <;> positivity [C.upper_pos]⟩
  left_pos := by cases dual <;> change 0<2*π*_ <;> simp <;> positivity [C.lower_pos]
  right_pos := by cases dual <;> change 0<2*π*_ <;> simp <;> positivity [C.upper_pos]

end AngularCone
end Muskat.Two
