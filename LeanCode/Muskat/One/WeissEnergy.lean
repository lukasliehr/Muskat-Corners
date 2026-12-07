module

public import Muskat.One.WeissWeight
public import Muskat.One.ConeClassification

@[expose] public section

/-! # The weighted Weiss energy and its exact two-profile variation -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

/-- The indicator convention in the weighted energies. -/
def density (A : Set ℂ) := A.indicator (fun _ => (1:ℝ))

theorem density_mul (A : Set ℂ) (f : ℂ → ℝ) (z : ℂ) : density A z * f z = A.indicator f z := by
  by_cases hz : z ∈ A <;> simp [density,hz]

def weissDensity (A : Set ℂ) (u : ℂ → ℝ) (z : ℂ) := diskWeight z * (gradientPair u u z + 2*density A z*u z) - 8*diskFactor z*(u z)^2

def weissEnergy (A : Set ℂ) (u : ℂ → ℝ) : ℝ := ∫ z in closedBall 0 1, weissDensity A u z

theorem continuous_pair {u v : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v) : Continuous (gradientPair u v) := by
  have C {f : ℂ → ℝ} (cf : ContDiff ℝ 1 f) (w : ℂ) : Continuous (spatialD w f) :=
    (cf.continuous_fderiv (by decide)).clm_apply continuous_const
  exact ((C cu 1).mul (C cv 1)).add ((C cu Complex.I).mul (C cv Complex.I))

theorem integrable_density {A : Set ℂ} (hA : MeasurableSet A) {u : ℂ → ℝ} (cu : ContDiff ℝ 1 u) :
    IntegrableOn (weissDensity A u) (closedBall 0 1) := by
  let K := closedBall (0:ℂ) 1
  have hK := isCompact_closedBall (0:ℂ) 1
  have c := diskWeight_smooth.continuous
  have hA' : IntegrableOn (A.indicator (fun z => diskWeight z * (2*u z))) K :=
    ((c.mul (continuous_const.mul cu.continuous)).continuousOn.integrableOn_compact hK).indicator hA
  have H := (((c.mul (continuous_pair cu cu)).continuousOn.integrableOn_compact hK).add hA').sub
    ((((continuous_const.mul diskFactor_continuous).mul (cu.continuous.pow 2)) :
      Continuous (fun z => 8*diskFactor z*(u z)^2)).continuousOn.integrableOn_compact hK)
  apply H.congr (ae_of_all _ (fun z => ?_))
  by_cases h : z ∈ A <;> simp [weissDensity,density,h] <;> ring

theorem radial_fderiv (u : ℂ → ℝ) (z : ℂ) : fderiv ℝ u z z = z.re*spatialD 1 u z + z.im*spatialD Complex.I u z := by
  have H : z = z.re • (1:ℂ) + z.im • Complex.I := by simp [Complex.real_smul]
  calc
    _ = fderiv ℝ u z (z.re • (1:ℂ) + z.im • Complex.I) := congrArg (fderiv ℝ u z) H
    _ = _ := by rw [map_add,map_smul,map_smul]; rfl

/-- Polarization moves all derivatives off the difference of the two fields.
The formula therefore needs no second derivative of either weak solution. -/
theorem weiss_difference {A B C : Set ℂ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hC : MeasurableSet C)
    {u v : ℂ → ℝ} (cu : ContDiff ℝ 1 u) (cv : ContDiff ℝ 1 v) (hu : WeakLap univ u (density B))
    (hv : WeakLap univ v (density C)) : weissEnergy A v - weissEnergy A u =
    ∫ z in closedBall 0 1, (v z-u z)*(diskWeight z*(2*density A z - density B z - density C z) +
      4*diskFactor z*(radialDefect u z + radialDefect v z)) := by
  let K := closedBall (0:ℂ) 1
  have hK := isCompact_closedBall (0:ℂ) 1
  let f (z : ℂ) := diskWeight z*(v z-u z)
  have cf : ContDiff ℝ 1 f := diskWeight_smooth.mul (cv.sub cu)
  have hf : tsupport f ⊆ K := (tsupport_mul_subset_left (f := diskWeight) (g := v-u)).trans diskWeight_support
  have hf' : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport _) hf
  have h (e : ℂ) (z : ℂ) : spatialD e f z = diskWeight z*(spatialD e v z-spatialD e u z) -
      4*diskFactor z*(z.re*e.re+z.im*e.im)*(v z-u z) := by
    have H := (diskWeight_smooth.differentiable (by decide) z).hasFDerivAt.mul
      ((cv.differentiable (by decide) z).hasFDerivAt.sub (cu.differentiable (by decide) z).hasFDerivAt)
    change HasFDerivAt f _ z at H
    rw [spatialD,H.fderiv]
    change diskWeight z*(spatialD e v z-spatialD e u z) + (v z-u z)*spatialD e diskWeight z = _
    rw [diskWeight_spatialD]; ring
  let Z (w : ℂ → ℝ) (P : Set ℂ) (z : ℂ) := gradientPair w f z + P.indicator f z
  have integrableZ {w : ℂ → ℝ} {D : Set ℂ} (cw : ContDiff ℝ 1 w) (hD : MeasurableSet D) : IntegrableOn (Z w D) K :=
    ((continuous_pair cw cf).continuousOn.integrableOn_compact hK).add ((cf.continuous.continuousOn.integrableOn_compact hK).indicator hD)
  have zeroZ {w : ℂ → ℝ} {D : Set ℂ} (cw : ContDiff ℝ 1 w) (hD : MeasurableSet D) (hw : WeakLap univ w (density D)) :
      (∫ z in K, Z w D z) = 0 := by
    have h₁ : ∀ z ∉ K, gradientPair w f z = 0 := by
      intro z hz
      have H (v : ℂ) : spatialD v f z = 0 := image_eq_zero_of_notMem_tsupport (fun h => hz (hf (spatialD_tsupport_subset v f h)))
      simp [gradientPair,H]
    have h₂ : ∀ z ∉ K, D.indicator f z = 0 := by
      intro z hz; by_cases h : z ∈ D <;> simp [h,image_eq_zero_of_notMem_tsupport (fun h' => hz (hf h'))]
    unfold Z
    rw [integral_add ((continuous_pair cw cf).continuousOn.integrableOn_compact hK) ((cf.continuous.continuousOn.integrableOn_compact hK).indicator hD),
      setIntegral_eq_integral_of_forall_compl_eq_zero h₁,setIntegral_eq_integral_of_forall_compl_eq_zero h₂,
      weak_dirichlet_identity hD cw hw cf hf',neg_add_cancel]
  unfold weissEnergy
  rw [← integral_sub (integrable_density hA cv) (integrable_density hA cu)]
  let F (z : ℂ) := weissDensity A v z-weissDensity A u z
  have hi : IntegrableOn F K := (integrable_density hA cv).sub (integrable_density hA cu)
  have eq (z : ℂ) : (v z-u z)*(diskWeight z*(2*density A z-density B z-density C z)+4*diskFactor z*(radialDefect u z+radialDefect v z)) = F z - Z u B z - Z v C z := by
    simp only [F,Z,weissDensity,gradientPair,h,radialDefect,radial_fderiv,← density_mul,Complex.one_re,Complex.one_im,Complex.I_re,Complex.I_im,f]
    ring
  simp_rw [eq]
  change (∫ z in K, F z) = ∫ z in K, (F - Z u B) z - Z v C z
  rw [integral_sub (hi.sub (integrableZ cu hB)) (integrableZ cv hC)]
  simp only [Pi.sub_apply]
  rw [integral_sub hi (integrableZ cu hB),
    zeroZ cv hC hv,zeroZ cu hB hu,sub_zero,sub_zero]

end Muskat.Proof
