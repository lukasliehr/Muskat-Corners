module

public import Muskat.One.Flux
public import Muskat.One.ScaleIntegral

@[expose] public section

/-! Reciprocal growth of the pressure-ray load from the obstacle and shell flux. -/

noncomputable section
open Set Filter MeasureTheory Function Real Metric InnerProductSpace
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof

theorem close_flux_inequality {b K A D J R V q : ℝ} (hb : 0 < b) (hK : 0 < K)
    (hA : 0 < A) (hD : 0 < D) (hJ : 0 < J) (hR : 0 < R) (hV : 0 ≤ V) (hq : 0 < q)
    (hsize : R ≤ 20*q) (hflux : ∀ l > 0, b*R ≤ (K+l*D)*V + (A/l)*(J*q)) :
    (b/2/(20*K+2*D*A*J/b)) * (R^2/q) ≤ V := by
  let l := 2*A*J*q/(b*R)
  have hl : 0 < l := by dsimp [l]; positivity
  have H := hflux l hl
  have he : A/l*(J*q) = b*R/2 := by dsimp [l]; field_simp
  rw [he] at H
  have Hp : b*R/2 ≤ (K+l*D)*V := by linarith
  have hK' : K*R ≤ 20*K*q := by nlinarith [mul_le_mul_of_nonneg_left hsize hK.le]
  have hlR : l*R = 2*A*J*q/b := by dsimp [l]; field_simp
  have hm : (K+l*D)*R ≤ (20*K+2*D*A*J/b)*q := by
    calc
      _ = K*R + D*(l*R) := by ring
      _ ≤ _ := by rw [hlR]; linarith [show D*(2*A*J*q/b) = (2*D*A*J/b)*q by ring]
  have HH := (mul_le_mul_of_nonneg_right Hp hR.le).trans (show (K+l*D)*V*R ≤ (20*K+2*D*A*J/b)*q*V by
    nlinarith [mul_le_mul_of_nonneg_right hm hV])
  have hd : 0 < 20*K+2*D*A*J/b := by positivity
  rw [← mul_div_assoc,div_mul_eq_mul_div,div_le_iff₀ hq,div_le_iff₀ hd]
  linarith

namespace CornerChart

variable {S : OneFluid} {x₀ : ℝ} (C : CornerChart (S.f 0) x₀)

theorem rayTrace_bound {t : ℝ} (ht : 0 < t) : ∃ M, ∀ x, |rayTrace S C.F t x| ≤ M := by
  obtain ⟨M,hM⟩ := (loading_defect S ht).1
  refine ⟨M,fun x => ?_⟩
  have hout : C.F (x : ℂ) ∉ below (S.f 0) := by
    change ¬ (C.F (x : ℂ)).im < S.f 0 (C.F (x : ℂ)).re
    rw [C.real_boundary]; exact lt_irrefl _
  simpa only [rayTrace, (S.pressure 0 le_rfl).2.2.2.1 _ hout,mul_zero,sub_zero,
    abs_of_nonneg (witness_nonneg S t _)] using (hM (C.F x)).2

theorem shellMoment_difference {t y s : ℝ} (ht : 0 < t) (hF : IsPressureCoordinate S x₀ C.F)
    (hy : 0 < y) (hs : 0 < s) :
    (C.shellMoment (witness S t) y s - C.shellMoment (witness S t) y 0)/s =
      fluxMass*t + (∫ x, fluxTest y x*(halfPoisson (rayTrace S C.F t) ⟨x,-s⟩ - rayTrace S C.F t x))/s := by
  let m := fluxTest y
  let h := rayTrace S C.F t
  let P (x : ℝ) := halfPoisson h ⟨x,-s⟩
  have ch : Continuous h := (witness_continuous S _).comp (C.F.continuous.comp Complex.continuous_ofReal)
  obtain ⟨M,hM⟩ := C.rayTrace_bound (S := S) ht
  have cP : Continuous P := (halfPoisson_continuous ch hM).comp
    (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have hi (f : ℝ → ℝ) (cf : Continuous f) : Integrable (fun x => m x * f x) :=
    ((fluxTest_continuous y).mul cf).integrable_of_hasCompactSupport (fluxTest_compact hy).mul_right
  have red (f : ℝ → ℝ) : (∫ x in Icc y (2*y), m x*f x) = ∫ x, m x*f x :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by simp [m,fluxTest_zero hy hx])
  have E (x : ℝ) : m x*witness S t (C.F ⟨x,-s⟩) = m x*(t*s)+m x*P x := by
    rw [witness_halfPoisson S ht C.F hF C.real_boundary x hs]; ring
  change ((∫ x in Icc y (2*y),m x*witness S t (C.F ⟨x,-s⟩))-
    (∫ x in Icc y (2*y),m x*witness S t (C.F ⟨x,-(0:ℝ)⟩)))/s = _
  rw [red,red]
  simp_rw [E]
  rw [integral_add (hi _ continuous_const) (hi _ cP),integral_mul_const,fluxTest_mass hy]
  simp only [neg_zero] 
  change ((fluxMass*(t*s)+(∫ x, m x*P x))-(∫ x,m x*h x))/s =
    fluxMass*t + (∫ x,m x*(P x-h x))/s
  simp_rw [mul_sub]
  rw [integral_sub (hi _ cP) (hi _ ch)]
  field_simp
  ring

/-- Uniform reciprocal flux estimate at all scales where the ray distance squared
dominates the potential at the apex. -/
theorem shellReciprocal {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    (hF : IsPressureCoordinate S x₀ C.F) :
    ∃ c > 0, ∃ r > 0, ∀ t > 0, ∀ y : ℝ, 0 < y → y ≤ r →
      witness S t (apex (S.f 0) x₀) ≤ C.rayRadius y^2 →
      let h := rayTrace S C.F t
      let R := t + poissonRatio h y
      c * (y / C.rayRadius y^2) * R^2 ≤ fluxVariation h y := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨k,hk,K,hK,hpair⟩ := fluxPairing_lower
  obtain ⟨A,hA,hgrad⟩ := obstacle_gradient_bound
  obtain ⟨J,hJ,r,hr,hweight⟩ := C.square_shell_bound hL.continuous hs
  let b := min k fluxMass
  let D := 25*π/2
  have hb : 0 < b := lt_min hk fluxMass_pos
  have hD : 0 < D := by dsimp [D]; positivity
  let c := b/2/(20*K+2*D*A*J/b)
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨c,hc,r,hr,?_⟩
  intro t ht y hy hyr hW
  let h := rayTrace S C.F t
  let R := t + poissonRatio h y
  let V := fluxVariation h y
  let ρ := C.rayRadius y
  let q := ρ^2/y
  change c*(y/ρ^2)*R^2 ≤ V
  have hρ : 0 < ρ := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have hq : 0 < q := by dsimp [q]; positivity
  have ch : Continuous h := (witness_continuous S t).comp (C.F.continuous.comp Complex.continuous_ofReal)
  have hn (x : ℝ) : 0 ≤ h x := witness_nonneg S t _
  obtain ⟨M,hm⟩ := C.rayTrace_bound (S := S) ht
  have hPR : 0 ≤ poissonRatio h y := mul_nonneg (inv_nonneg.mpr pi_pos.le)
    (integral_nonneg (fun x => div_nonneg (hn _) (by positivity)))
  have hR : 0 < R := add_pos_of_pos_of_nonneg ht hPR
  have hV : 0 ≤ V := mul_nonneg (by positivity : 0 ≤ 2*y^2/π)
    (integral_nonneg (fun x => div_nonneg (hn _) (sq_nonneg _)))
  have hmA := (pressure_domain_isOpen (S.pressure t ht.le)).measurableSet.diff
    (pressure_domain_isOpen (S.pressure 0 le_rfl)).measurableSet
  have hgW := hgrad hmA (witness_spec S ht).1 (witness_nonneg S t) (witness_weak S ht.le)
  have hRval : witness S t (pressureRay C.F y)/y = R := by
    rw [witness_eq_potential S ht.le]; exact pressure_ray_formula S ht C.F hF C.real_boundary hy
  have hsize : R ≤ 20*q := by
    have H := quadratic_growth hmA (witness_continuous S t) (witness_nonneg S t) (witness_weak S ht.le)
      (apex (S.f 0) x₀) (pressureRay C.F y)
    have he : dist (pressureRay C.F y) (apex (S.f 0) x₀) = ρ := by
      simp only [ρ,rayRadius,pressureRay,C.tip,dist_eq_norm]
    rw [he] at H
    rw [← hRval]
    dsimp only [q]
    rw [← mul_div_assoc,div_le_div_iff_of_pos_right hy]
    linarith
  have Hvar : c*(R^2/q) ≤ V := close_flux_inequality hb hK hA hD hJ hR hV hq hsize (by
    intro l hl
    have hlow (s : ℝ) (hs : 0 < s) (hsy : s ≤ y) :
        b*R -K*V ≤ (C.shellMoment (witness S t) y s-C.shellMoment (witness S t) y 0)/s := by
      rw [C.shellMoment_difference ht hF hy hs]
      have H := hpair ch hn hm hy hs hsy
      dsimp only [R]
      linarith [mul_le_mul_of_nonneg_right (min_le_left k fluxMass) hPR,
        mul_le_mul_of_nonneg_right (min_le_right k fluxMass) ht.le]
    have Hu := C.shellMoment_test_upper (witness_spec S ht).1 hA hgW hy hl (hweight y hy hyr) hlow
    have Hm := trace_mass_le_variation ch hn hm hy
    change b*R-K*V ≤ (l/y^2)*(∫ x in Icc y (2*y),h x) + A/l*(J*ρ^2/y) at Hu
    have he : J*ρ^2/y = J*q := by dsimp [q]; ring
    rw [he] at Hu
    change (∫ x in Icc y (2*y),h x)/y^2 ≤ D*V at Hm
    linarith [mul_le_mul_of_nonneg_left Hm hl.le,
      show (l/y^2)*(∫ x in Icc y (2*y),h x) = l*((∫ x in Icc y (2*y),h x)/y^2) by ring])
  apply le_trans _ Hvar
  apply le_of_eq; dsimp [q]; field_simp

end CornerChart
end Muskat.Proof
