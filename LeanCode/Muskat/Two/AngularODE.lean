module

public import Muskat.Two.AngularMeasure
public import Muskat.Two.AngularRadial

@[expose] public section

/-! # Exact transfer solutions on each constant-conductivity arc -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric unitInterval Real Complex
open scoped ENNReal NNReal Topology BoundedContinuousFunction Interval

namespace Muskat.Two

theorem unitPhase_derivative (k t : ℝ) :
    HasDerivAt (fun x : ℝ => unitPhase (k*x)) ((k:ℂ)*Complex.I*unitPhase (k*t)) t := by
  have H := (((hasDerivAt_id t).const_mul k).ofReal_comp.mul_const Complex.I).cexp
  apply H.congr_deriv
  simp only [id_eq,mul_one,unitPhase];ring

/-- A continuous pair satisfying the two integral equations on a closed arc
is a diagonally rescaled rotation, up to one complex constant. -/
theorem arc_rotation {u v : ℝ → ℝ} (hu : Continuous u) (hv : Continuous v)
    {l r ω m : ℝ} (hm : m ≠ 0)
    (h₁ : ∀ t ∈ Icc l r, u t = u l - ω/m * ∫ s in l..t, v s)
    (h₂ : ∀ t ∈ Icc l r, v t = v l + ω*m * ∫ s in l..t, u s) :
    ∃ A : ℂ, ∀ t ∈ Icc l r, (⟨u t,v t⟩ : ℂ) = AngularRadial.arc m ω A t := by
  let q (t : ℝ) : ℂ := (u t:ℂ)+(v t/m:ℝ)*Complex.I
  have cq : Continuous q := (Complex.continuous_ofReal.comp hu).add
      ((Complex.continuous_ofReal.comp (hv.div_const m)).mul continuous_const)
  have fder {f : ℝ → ℝ} (hf : Continuous f) (t : ℝ) :
      HasDerivAt (fun t => ∫ s in l..t, f s) (f t) t :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt
  have D (t : ℝ) (ht : t ∈ Icc l r) :
      HasDerivWithinAt q ((ω:ℂ)*Complex.I*q t) (Icc l r) t := by
    have d₁ : HasDerivWithinAt u (-(ω/m*v t)) (Icc l r) t := by
      have hh := ((fder hv t).const_mul (ω/m)).const_sub (u l)
      exact hh.hasDerivWithinAt.congr (fun s hs => h₁ s hs) (h₁ t ht)
    have d₂ : HasDerivWithinAt v (ω*m*u t) (Icc l r) t :=
      (((fder hu t).const_mul (ω*m)).const_add (v l)).hasDerivWithinAt.congr
        (fun s hs => h₂ s hs) (h₂ t ht)
    have H := d₁.ofReal_comp.add ((d₂.div_const m).ofReal_comp.mul_const Complex.I)
    apply H.congr_deriv
    dsimp [q]
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im] <;> field_simp [hm] <;> ring
  let A (t : ℝ) := q t * unitPhase (-ω*t)
  have ca : Continuous A := cq.mul (unitPhase_continuous.comp (continuous_const.mul continuous_id))
  have da (t : ℝ) (ht : t ∈ Ico l r) : HasDerivWithinAt A 0 (Ici t) t := by
    have H := (D t ⟨ht.1,ht.2.le⟩).mul (unitPhase_derivative (-ω) t).hasDerivWithinAt
    apply (H.congr_deriv _).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
    push_cast;ring
  refine ⟨A l,fun t ht => ?_⟩
  have H := constant_of_has_deriv_right_zero ca.continuousOn da t ht
  change q t*unitPhase (-ω*t)=A l at H
  have hi : unitPhase (-ω*t)*unitPhase (ω*t)=1 := by rw [← unitPhase_add,show -ω*t+ω*t=0 by ring];simp [unitPhase]
  have hw : q t = A l*unitPhase (ω*t) := by rw [← H,mul_assoc,hi,mul_one]
  rw [AngularRadial.arc,← hw]
  apply Complex.ext <;> simp [q,stretch,Complex.mul_re,Complex.mul_im] <;> field_simp [hm]

namespace AngularCone
variable (C : AngularCone)

/-- The phase measured from the lower bisector starts on the left interface. -/
def theta (t : ℝ) : ℝ := -C.lowerAngle+2*π*t

@[simp] theorem theta_zero : C.theta 0 = -C.lowerAngle := by simp [theta]
@[simp] theorem theta_one : C.theta 1 = 2*π-C.lowerAngle := by simp [theta];ring
@[simp] theorem theta_split : C.theta C.splitPoint = C.lowerAngle := by
  dsimp [theta,splitPoint]; field_simp [pi_ne_zero];ring

/-- The eigenvectors of the compact inverse are actual two-arc transfer modes. -/
theorem eigen_arcs {ev k : ℝ} (hk : k^2*ev=1)
    (f : AngularInverse.MeanZero (C.weights false).measure)
    (he : AngularInverse.inverse (C.weights false).measure (C.weights true).measure f = ev • f) :
    ∃ a b : C(I,ℝ), ∃ A B : ℂ,
      ((f:AngularInverse.Space (C.weights false).measure) : I → ℝ) =ᵐ[(C.weights false).measure] a ∧
      a 1=a 0 ∧ b 1=b 0 ∧
      (∀ t : I, t ≤ C.splitPoint → (⟨a t,b t⟩:ℂ) = AngularRadial.arc C.lower k A (C.theta t)) ∧
      (∀ t : I, C.splitPoint ≤ t → (⟨a t,b t⟩:ℂ) = AngularRadial.arc C.upper k B (C.theta t)) := by
  let μ := (C.weights false).measure
  let ν := (C.weights true).measure
  obtain ⟨a,b,ha,hb,hap,hbp,had,hbd⟩ := AngularInverse.eigen_system μ ν hk f he
  let proveArc (l r : I) (m : ℝ) (hm : m ≠ 0)
      (hs : ∀ t : I, l ≤ t → t ≤ r → ∃ p q : ℝ≥0,
        μ.restrict (Ioc l t) = p • volume.restrict (Ioc l t) ∧
        ν.restrict (Ioc l t) = q • volume.restrict (Ioc l t) ∧ (p:ℝ)=2*π*m ∧ (q:ℝ)=2*π/m) :
      ∃ A : ℂ, ∀ t : I, l ≤ t → t ≤ r → (⟨a t,b t⟩:ℂ) = AngularRadial.arc m k A (C.theta t) := by
    have H (s : ℝ) (hs' : s ∈ Icc (l:ℝ) (r:ℝ)) :
        ArcWeight.lift a s = ArcWeight.lift a l - (k*2*π)/m * ∫ t in (l:ℝ)..s, ArcWeight.lift b t ∧
        ArcWeight.lift b s = ArcWeight.lift b l + (k*2*π)*m * ∫ t in (l:ℝ)..s, ArcWeight.lift a t := by
      let x : I := ⟨s,l.2.1.trans hs'.1,hs'.2.trans r.2.2⟩
      obtain ⟨p,q,hp,hq,hpm,hqm⟩ := hs x hs'.1 hs'.2
      have h₁ := (C.weights false).primitive_increment a hs'.1 hp
      have h₂ := (C.weights true).primitive_increment b hs'.1 hq
      rw [hpm] at h₁; rw [hqm] at h₂
      change ArcWeight.lift a (x:ℝ) = _ ∧ ArcWeight.lift b (x:ℝ) = _
      rw [ArcWeight.lift_coe,ArcWeight.lift_coe,ArcWeight.lift_coe,ArcWeight.lift_coe]
      change (∫ t in Iic x, _ ∂μ) - _ = _ at h₁
      change (∫ t in Iic x, _ ∂ν) - _ = _ at h₂
      constructor
      · rw [had x,had l]; linear_combination -k*h₂
      · rw [hbd x,hbd l]; linear_combination k*h₁
    obtain ⟨A,hA⟩ := arc_rotation (ArcWeight.lift_continuous a) (ArcWeight.lift_continuous b) hm
      (fun t ht => (H t ht).1) (fun t ht => (H t ht).2)
    refine ⟨A*unitPhase (k*C.lowerAngle),fun t ht hu => ?_⟩
    have HA := hA (t:ℝ) ⟨ht,hu⟩
    rw [ArcWeight.lift_coe,ArcWeight.lift_coe] at HA
    rw [HA,AngularRadial.arc,AngularRadial.arc,mul_assoc A (unitPhase _),← unitPhase_add]
    congr 3;dsimp [theta];ring
  obtain ⟨A,hA⟩ := proveArc 0 C.splitPoint C.lower C.lower_pos.ne' (fun t _ ht =>
    ⟨_,_,(C.weights false).measure_restrict_left ht,(C.weights true).measure_restrict_left ht,rfl,by change 2*π*_⁻¹=2*π/_;rw [div_eq_mul_inv]⟩)
  obtain ⟨B,hB⟩ := proveArc C.splitPoint 1 C.upper C.upper_pos.ne' (fun t _ _ =>
    ⟨_,_,(C.weights false).measure_restrict_right le_rfl,(C.weights true).measure_restrict_right le_rfl,rfl,by change 2*π*_⁻¹=2*π/_;rw [div_eq_mul_inv]⟩)
  exact ⟨a,b,A,B,ha,hap,hbp,(fun t => hA t unitInterval.nonneg'),(fun t ht => hB t ht unitInterval.le_one')⟩

end AngularCone
end Muskat.Two
