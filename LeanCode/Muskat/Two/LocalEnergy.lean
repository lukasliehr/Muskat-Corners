module

public import Muskat.Two.Transmission

@[expose] public section

/-! Local mean-normalized estimates on disks. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

theorem finiteMeasure_cauchy {E : Type*} [MeasurableSpace E] {ν : Measure E}
    [IsFiniteMeasure ν] (hm : 0 < ν.real univ) {f : E → ℝ} (hi : Integrable f ν)
    (hi₂ : Integrable (fun x => f x^2) ν) :
    (∫ x, f x ∂ν)^2 ≤ ν.real univ * ∫ x, f x^2 ∂ν := by
  let M := ν.real univ
  let total := ∫ x, f x ∂ν
  let m := total/M
  have he (x : E) : (f x-m)^2 = f x^2 - 2*m*f x + m^2 := by ring
  have hh := integral_nonneg (μ := ν) (f := fun x => (f x - m)^2) (fun x => sq_nonneg (f x-m))
  have hadd := integral_add (hi₂.sub (hi.const_mul (2*m))) (integrable_const (m^2))
  simp only [Pi.sub_apply] at hadd
  simp only [he,hadd,
    integral_sub hi₂ (hi.const_mul (2*m)),integral_const_mul,integral_const,smul_eq_mul] at hh
  change 0 ≤ (∫ x, f x^2 ∂ν) -2*m*total+M*m^2 at hh
  have hx : m*M = total := div_mul_cancel₀ _ hm.ne'
  have hh' := mul_nonneg hh hm.le
  change total^2 ≤ M*(∫ x, f x^2 ∂ν)
  nlinarith [congrArg (fun y : ℝ => y^2) hx,congrArg (fun y : ℝ => y*total) hx]

def chord (x y : ℂ) (s : ℝ) : ℂ := (1-s) • x+s • y

theorem chord_continuous : Continuous (fun p : (ℂ × ℂ) × ℝ => chord p.1.1 p.1.2 p.2) := by
  unfold chord; fun_prop

theorem energy_chord_bound {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (x y : ℂ) :
    (u y-u x)^2 ≤ ‖y-x‖^2 * ∫ s in Icc (0:ℝ) 1, ‖fderiv ℝ u (chord x y s)‖^2 := by
  let F (s) := fderiv ℝ u (chord x y s) (y-x)
  have hc : Continuous (chord x y) := by unfold chord; fun_prop
  have hF : Continuous F := ((hu.continuous_fderiv (by decide)).comp hc).clm_apply continuous_const
  have hd (s : ℝ) : HasDerivAt (u ∘ chord x y) (F s) s := by
    have hh : HasDerivAt (chord x y) (y-x) s := by
      have h := ((((hasDerivAt_id s).const_sub 1).smul_const x).add ((hasDerivAt_id s).smul_const y))
      change HasDerivAt (fun s : ℝ => (1-s) • x+s • y) (y-x) s
      simpa only [Pi.add_def,one_smul,neg_smul,sub_eq_neg_add,id] using h
    exact (hu.differentiable (by decide) _).hasFDerivAt.comp_hasDerivAt s hh
  have hfund := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
    (fun s _ => hd s) (hF.intervalIntegrable ..)
  simp only [Function.comp_apply,chord,sub_self,zero_smul,one_smul,zero_add,sub_zero,add_zero] at hfund
  rw [intervalIntegral.integral_of_le zero_le_one,setIntegral_congr_set (Ioc_ae_eq_Icc)] at hfund
  let J := Icc (0:ℝ) 1
  let ν := (volume : Measure ℝ).restrict J
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hν : ν.real univ = 1 := by simp [ν,J,measureReal_def,Real.volume_Icc]
  have h₁ : Integrable F ν := hF.continuousOn.integrableOn_compact isCompact_Icc
  have h₂ : Integrable (fun x => F x^2) ν := (hF.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  have hcs := finiteMeasure_cauchy (show 0<ν.real univ by rw [hν]; norm_num) h₁ h₂
  rw [hν,one_mul] at hcs
  rw [← hfund]
  apply hcs.trans
  rw [← integral_const_mul]
  have hgrad : Integrable (fun s => ‖fderiv ℝ u (chord x y s)‖^2) ν :=
    (((hu.continuous_fderiv (by decide)).comp hc).norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
  apply integral_mono h₂ (hgrad.const_mul _)
  intro s
  change (fderiv ℝ u (chord x y s) (y-x))^2 ≤ _
  have hh := (fderiv ℝ u (chord x y s)).le_opNorm (y-x)
  rw [← sq_abs (fderiv ℝ u (chord x y s) (y-x))]
  exact ((sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hh).trans_eq (by ring)

/-- The map x ↦ (1-s)x+sy distorts area by at most four on the first half
of a chord in a convex disk. The integrand need only be measurable and
integrable on that disk. -/
theorem halfChord_energy {K : Set ℂ} (hconv : Convex ℝ K) (hm : MeasurableSet K)
    {y : ℂ} {s : ℝ} (hy : y ∈ K) (hs : s ∈ Icc (0:ℝ) (1/2)) {h : ℂ → ℝ} (hi : IntegrableOn h K)
    (hn : ∀ z, 0 ≤ h z) :
    (∫ x in K, h (chord x y s)) ≤ 4 * ∫ z in K, h z := by
  let H := K.indicator h
  have hp : 0 < 1-s := by linarith [hs.2]
  have hsm (x : ℂ) (hx : x ∈ K) : chord x y s ∈ K :=
    hconv hx hy (by linarith [hs.2]) hs.1 (by ring)
  have hJ : (∫ x, H (chord x y s)) = ((1-s)^2)⁻¹*(∫ z in K, h z) := by
    have hh := volume.integral_comp_smul_of_nonneg (fun z : ℂ => H (z+s • y)) (1-s) (hR := hp.le)
    simp only [Complex.finrank_real_complex,smul_eq_mul,integral_add_right_eq_self H (s • y)] at hh
    simpa only [H,integral_indicator hm,chord] using hh
  have hI : Integrable (fun x : ℂ => H (chord x y s)) := by
    exact (integrable_comp_smul_iff volume (fun z : ℂ => H (z+s • y)) hp.ne').mpr
      ((hi.integrable_indicator hm).comp_add_right (s • y))
  have hsub : (∫ x in K, H (chord x y s)) ≤ ∫ x, H (chord x y s) :=
    setIntegral_le_integral hI (.of_forall fun x => Set.indicator_nonneg (fun z _ => hn z) _)
  rw [hJ] at hsub
  have heq : (∫ x in K, h (chord x y s)) = ∫ x in K, H (chord x y s) :=
    setIntegral_congr_fun hm (fun x hx => (indicator_of_mem (hsm x hx) h).symm)
  rw [heq]
  apply hsub.trans
  apply mul_le_mul_of_nonneg_right _ (integral_nonneg hn)
  rw [← one_div,div_le_iff₀ (sq_pos_of_pos hp)]
  have hh : 1/2 ≤ 1-s := by linarith [hs.2]
  nlinarith [mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1/2) hh]

/-- The area mean over the closed disk. -/
def diskMean (u : ℂ → ℝ) (c : ℂ) (R : ℝ) :=
  (∫ x in closedBall c R, u x)/volume.real (closedBall c R)

/-- Poincaré on a compact convex planar set of positive area. The scale R
bounds the containing disk radius. The averaging set itself can be a rectangle. -/
theorem convexPoincare_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u)
    {K : Set ℂ} (hK : IsCompact K) (hconv : Convex ℝ K) (hp : 0 < volume.real K)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hbound : K ⊆ closedBall c R) :
    (∫ x in K, (u x-(∫ z in K, u z)/volume.real K)^2) ≤ 16*R^2 * ∫ z in K, ‖fderiv ℝ u z‖^2 := by
  let J := Icc (0:ℝ) 1
  let ν := (volume : Measure ℂ).restrict K
  let nuT := (volume : Measure ℝ).restrict J
  let M := volume.real K
  have hMp : 0 < M := hp
  let H (z : ℂ) := ‖fderiv ℝ u z‖^2
  have hc : Continuous H := (hu.continuous_fderiv (by decide)).norm.pow 2
  have hm : MeasurableSet K := hK.measurableSet
  letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  letI : IsFiniteMeasure nuT := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hM : ν.real univ = M := measureReal_restrict_apply_univ _
  have hJ : nuT.real univ = 1 := by simp [nuT,J,measureReal_def,Real.volume_Icc]
  have hi (g : ℂ → ℝ) (h : Continuous g) : Integrable g ν := h.continuousOn.integrableOn_compact hK
  let E := ∫ z, H z ∂ν
  have hE : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  let P (p : ℂ × ℂ) := (u p.1-u p.2)^2
  let F (p : (ℂ × ℂ) × ℝ) := H (chord p.1.1 p.1.2 p.2)
  have hcP : Continuous P := ((hu.continuous.comp continuous_fst).sub (hu.continuous.comp continuous_snd)).pow 2
  have hP : Integrable P (ν.prod ν) := by
    dsimp only [ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact hcP.continuousOn.integrableOn_compact (hK.prod hK)
  have hF : Integrable F ((ν.prod ν).prod nuT) := by
    dsimp only [ν,nuT]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hc.comp chord_continuous).continuousOn.integrableOn_compact ((hK.prod hK).prod isCompact_Icc)
  have hslice (s : ℝ) : Integrable (fun p : ℂ × ℂ => F (p,s)) (ν.prod ν) := by
    dsimp only [ν]
    rw [Measure.prod_restrict,← Measure.volume_eq_prod]
    exact ((hc.comp chord_continuous).comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      (hK.prod hK)
  have hch (s : ℝ) (hs : s ∈ J) : (∫ p, F (p,s) ∂ν.prod ν) ≤ 4*M*E := by
    have hh (t) (ht : t ∈ Icc (0:ℝ) (1/2)) :
        (∫ y, ∫ x, H (chord x y t) ∂ν ∂ν) ≤ 4*M*E := by
      have h := integral_mono_ae (hslice t).integral_prod_right (integrable_const (4*E))
        (f := fun y => ∫ x, H (chord x y t) ∂ν) (by
          filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hm] with y hy
          exact halfChord_energy hconv hm hy ht (hi H hc) (fun z => sq_nonneg _))
      rw [integral_const,hM,smul_eq_mul] at h
      exact h.trans_eq (by ring)
    by_cases h : s ≤ 1/2
    · rw [integral_prod_symm _ (hslice _)]
      exact hh s ⟨hs.1,h⟩
    · rw [integral_prod _ (hslice _)]
      have he (x y : ℂ) : F ((x,y),s) = H (chord y x (1-s)) := by
        dsimp only [F,chord]
        rw [sub_sub_cancel,add_comm]
      simp_rw [he]
      exact hh (1-s) ⟨sub_nonneg.mpr hs.2,by linarith⟩
  have hdouble : (∫ p, P p ∂ν.prod ν) ≤ (2*R)^2*(4*M*E) := by
    have h := integral_mono_ae hP (hF.integral_prod_left.const_mul ((2*R)^2))
      (g := fun p => (2*R)^2*(∫ s, F (p,s) ∂nuT)) (by
        have hmem : ∀ᵐ p ∂ν.prod ν, p ∈ K ×ˢ K := by
          dsimp only [ν]; rw [Measure.prod_restrict]; exact self_mem_ae_restrict (hm.prod hm)
        filter_upwards [hmem] with p hp
        have hl := energy_chord_bound hu p.1 p.2
        have hd : ‖p.2-p.1‖ ≤ 2*R := by
          rw [← dist_eq_norm]; linarith [dist_triangle p.2 c p.1,show dist p.2 c ≤ R from hbound hp.2,
            show dist c p.1 ≤ R from (dist_comm _ _).trans_le (hbound hp.1)]
        change (u p.1-u p.2)^2 ≤ _
        rw [← neg_sq (u p.1-u p.2),neg_sub]
        exact hl.trans (mul_le_mul_of_nonneg_right
          ((sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hd) (integral_nonneg (fun _ => sq_nonneg _))))
    rw [integral_const_mul,← integral_prod F hF,integral_prod_symm F hF] at h
    apply h.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    have hh := integral_mono_ae hF.integral_prod_right (integrable_const (4*M*E))
      (by filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Icc] with s hs using hch s hs)
    simpa only [integral_const,hJ,smul_eq_mul,one_mul] using hh
  have hm1 (x : ℂ) : (u x-(∫ z in K,u z)/volume.real K)^2 ≤ M⁻¹*(∫ y, P (x,y) ∂ν) := by
    have hc' : Continuous (fun y => u x-u y) := continuous_const.sub hu.continuous
    have hh := finiteMeasure_cauchy (hM ▸ hp : 0 < ν.real univ) (hi _ hc') (hi _ (hc'.pow 2))
    rw [integral_sub (integrable_const (u x)) (hi _ hu.continuous),integral_const,hM,smul_eq_mul] at hh
    change (u x-(∫ y,u y ∂ν)/M)^2 ≤ M⁻¹*_
    rw [inv_mul_eq_div]
    apply (le_div_iff₀ hMp).mpr
    field_simp [hMp.ne']
    nlinarith
  have hleft := integral_mono (hi _ ((hu.continuous.sub continuous_const).pow 2))
    (hP.integral_prod_left.const_mul M⁻¹) hm1
  rw [integral_const_mul,← integral_prod P hP] at hleft
  apply hleft.trans
  change M⁻¹*(∫ p, P p ∂ν.prod ν) ≤ 16*R^2*E
  rw [inv_mul_eq_div,div_le_iff₀ hMp]
  exact hdouble.trans_eq (by ring)

/-- Disk Poincaré with area-mean normalization, including boundary values. -/
theorem diskPoincare_smooth {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (c : ℂ) {R : ℝ} (hR : 0 < R) :
    (∫ x in closedBall c R, (u x-diskMean u c R)^2) ≤
      16*R^2 * ∫ z in closedBall c R, ‖fderiv ℝ u z‖^2 := by
  apply convexPoincare_smooth hu (isCompact_closedBall _ _) (convex_closedBall ..) _ hR Subset.rfl
  simp [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_ofReal hR.le,pow_pos hR,Real.pi_pos]

/-- A fixed unit-disk gauge controls the full L² norm on every enclosing
disk. This makes gradients converging in local L² give Cauchy primitives. -/
theorem diskPoincare_fixedMean {u : ℂ → ℝ} (hu : ContDiff ℝ 1 u) (h₀ : diskMean u 0 1 = 0)
    {R : ℝ} (hR : 1 ≤ R) :
    (∫ x in closedBall 0 R, u x^2) ≤ (2+2*R^2)*(16*R^2) *
      ∫ x in closedBall 0 R, ‖fderiv ℝ u x‖^2 := by
  let K := closedBall (0:ℂ) R
  let B := closedBall (0:ℂ) 1
  let m := diskMean u 0 R
  let E := ∫ x in K, (u x-m)^2
  have E₀ : 0 ≤ E := integral_nonneg (fun _ => sq_nonneg _)
  have hRp := zero_lt_one.trans_le hR
  have hB : volume.real B = Real.pi := by simp [B,measureReal_def]
  have hK : volume.real K = R^2*Real.pi := by simp [K,measureReal_def,ENNReal.toReal_ofReal hRp.le]
  have hi {s : ℝ} {f : ℂ → ℝ} (hf : Continuous f) : IntegrableOn f (closedBall 0 s) :=
    hf.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hmean : ∫ z in B, u z = 0 := by
    change (∫ z in B, u z)/volume.real B = 0 at h₀
    rw [hB] at h₀
    exact (div_eq_zero_iff.mp h₀).resolve_right Real.pi_ne_zero
  have hloc : Real.pi * m^2 ≤ E := by
    let ν := (volume : Measure ℂ).restrict B
    letI : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr (isCompact_closedBall _ _).measure_lt_top.ne
    have hm : ν.real univ = Real.pi := (measureReal_restrict_apply_univ _).trans hB
    have hc := hu.continuous.sub (continuous_const (y := m))
    have hh := finiteMeasure_cauchy (show 0<ν.real univ from hm ▸ Real.pi_pos)
      (hi (s := 1) hc) (hi (s := 1) (hc.pow 2))
    have he : (∫ z in B, u z - m) = -Real.pi*m := by
      rw [integral_sub (hi hu.continuous) (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne),
        hmean,setIntegral_const,hB,smul_eq_mul,zero_sub,neg_mul]
    change (∫ z in B, u z-m)^2 ≤ ν.real univ * ∫ z in B, (u z-m)^2 at hh
    rw [he,hm] at hh
    have hs : B ⊆ K := closedBall_subset_closedBall hR
    have hmono : (∫ z in B, (u z-m)^2) ≤ E :=
      setIntegral_mono_set (hi (hc.pow 2)) (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hs)
    have haux : Real.pi*m^2 ≤ ∫ z in B, (u z-m)^2 := by
      apply (le_of_mul_le_mul_left _ Real.pi_pos)
      nlinarith
    exact haux.trans hmono
  have hD := diskPoincare_smooth hu 0 hRp
  change E ≤ 16*R^2*(∫ z in K, ‖fderiv ℝ u z‖^2) at hD
  have hh (z : ℂ) : u z^2 ≤ 2*(u z-m)^2+2*m^2 := by nlinarith [sq_nonneg (u z-2*m)]
  have he := integral_mono (hi (s := R) (hu.continuous.pow 2))
    (hi (s := R) ((continuous_const.mul ((hu.continuous.sub continuous_const).pow 2)).add continuous_const)) hh
  have hi' : IntegrableOn (fun z => (u z-m)^2) K := hi ((hu.continuous.sub continuous_const).pow 2)
  change (∫ z in K, u z^2) ≤ ∫ z in K, 2*(u z-m)^2+2*m^2 at he
  rw [integral_add (hi'.const_mul 2) (integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne),
    integral_const_mul,setIntegral_const,hK,smul_eq_mul] at he
  change (∫ z in K, u z^2) ≤ 2*E + R^2*Real.pi*(2*m^2) at he
  apply he.trans
  calc
    _ ≤ (2+2*R^2)*E := by nlinarith [mul_le_mul_of_nonneg_left hloc (sq_nonneg R)]
    _ ≤ _ := by rw [mul_assoc]; gcongr

end Muskat.Two
