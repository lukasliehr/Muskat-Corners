module

public import Muskat.Analysis.HalfplanePoisson

@[expose] public section

/-! A local estimate of the boundary integral of a positive harmonic function. -/

noncomputable section

open Set Metric Filter Function MeasureTheory InnerProductSpace Real
open scoped Topology

namespace Muskat.Proof

/-- The mass on the diameter of a half-disk is controlled by one interior value.
The positivity assumption is local to the large half-disk. -/
theorem halfDisk_boundary_integral_le {u : ℂ → ℝ} {y : ℝ} (hy : 0 < y)
    (hu : HarmonicOnNhd u {w | w.im < 0 ∧ ‖w‖ < 100*y})
    (hc : ContinuousOn u {w | w.im ≤ 0}) (hn : ∀ w : ℂ, w.im ≤ 0 → ‖w‖ ≤ 100*y → 0 ≤ u w) :
    (∫ x in Icc (-(2*y)) (2*y), u (x : ℂ)) ≤ 20 * π * y * u ⟨0,-y⟩ := by
  let φ : ContDiffBump (0 : ℝ) := ⟨2*y,3*y,by positivity,by linarith⟩
  let k (x : ℝ) := φ x * max 0 (u (x : ℂ))
  have hline : Continuous fun x : ℝ => u (x : ℂ) :=
    hc.comp_continuous Complex.continuous_ofReal (fun _ => le_refl (0 : ℝ))
  have hk : Continuous k := φ.continuous.mul (continuous_const.max hline)
  have hk₀ (x : ℝ) : 0 ≤ k x := mul_nonneg φ.nonneg (le_max_left _ _)
  have hkc : HasCompactSupport k := φ.hasCompactSupport.mul_right
  have hki := hk.integrable_of_hasCompactSupport hkc (μ := volume)
  have hsupport (x : ℝ) (h : k x ≠ 0) : |x| < 3*y := by
    have H : x ∈ support (φ : ℝ → ℝ) := fun he => h (by simp [k,he])
    rw [φ.support_eq] at H
    simpa [φ, mem_ball, Real.dist_eq] using H
  obtain ⟨M,hM⟩ := hk.bounded_above_of_compact_support hkc
  have Hm (x : ℝ) : |k x| ≤ M := by simpa [abs_of_nonneg (hk₀ x)] using hM x
  let A := ∫ x, k x
  have hA : 0 ≤ A := integral_nonneg hk₀
  let K (a t : ℝ) (x : ℝ) := k x * t / ((x-a)^2+t^2)
  have hK (a t : ℝ) (ht : 0 < t) : Integrable (K a t) := by
    have hd : Continuous (fun x : ℝ => t/((x-a)^2+t^2)) := by fun_prop (disch := intros; positivity)
    have h := (hk.mul hd).integrable_of_hasCompactSupport (μ := volume) hkc.mul_right
    simpa [K,Pi.mul_def,mul_div_assoc] using h
  have hcenter : A/(10*π*y) ≤ halfPoisson k ⟨0,-y⟩ := by
    have HI : (∫ x, k x/(10*y)) ≤ ∫ x, K 0 y x := by
      apply integral_mono (hki.div_const _) (hK 0 y hy)
      intro x
      by_cases hx : k x = 0
      · simp [hx,K]
      have h := hsupport x hx
      change k x/(10*y) ≤ k x*y/((x-0)^2+y^2)
      rw [sub_zero, mul_div_assoc (k x) y, div_eq_mul_inv (k x) (10*y)]
      apply mul_le_mul_of_nonneg_left _ (hk₀ x)
      rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_abs x, sq_lt_sq₀ (abs_nonneg x) (show 0 ≤ 3*y by positivity) |>.mpr h]
    rw [integral_div] at HI
    rw [halfPoisson_formula _ _ hy]
    calc
      _ = π⁻¹*(A/(10*y)) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left HI (inv_pos.mpr pi_pos).le
  have houter (w : ℂ) (hw : ‖w‖ = 100*y) (hwi : w.im ≤ 0) :
      halfPoisson k w ≤ A/(25*π*y) := by
    by_cases h : w.im = 0
    · have he : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h)
      have hr : |w.re| = 100*y := by nth_rw 1 [he] at hw; simpa using hw
      have hk0 : k w.re = 0 := by by_contra hn'; linarith [hsupport _ hn']
      rw [he,halfPoisson_real,hk0]; positivity
    let t := -w.im
    have ht : 0 < t := neg_pos.mpr (lt_of_le_of_ne hwi h)
    have hwt : w = ⟨w.re,-t⟩ := Complex.ext rfl (by simp [t])
    have ht' : t ≤ 100*y := by rw [← hw]; exact (neg_le_abs _).trans (Complex.abs_im_le_norm w)
    have HI : (∫ x, K w.re t x) ≤ ∫ x, k x/(25*y) := by
      apply integral_mono (hK _ _ ht) (hki.div_const _)
      intro x
      by_cases hx : k x = 0
      · simp [K,hx]
      have hdist := norm_sub_norm_le w (x : ℂ)
      rw [hw, Complex.norm_real,Real.norm_eq_abs] at hdist
      have hd : 50*y ≤ ‖w-(x : ℂ)‖ := by linarith [hsupport _ hx]
      have hdsq : (50*y)^2 ≤ (x-w.re)^2+t^2 := by
        have := (sq_le_sq₀ (show 0 ≤ 50*y by positivity) (norm_nonneg _)).mpr hd
        rw [Complex.sq_norm,Complex.normSq_apply] at this
        simp only [Complex.sub_re,Complex.ofReal_re,Complex.sub_im,Complex.ofReal_im,sub_zero] at this
        dsimp only [t]; nlinarith
      change k x*t/((x-w.re)^2+t^2) ≤ k x/(25*y)
      rw [mul_div_assoc (k x) t,div_eq_mul_inv (k x) (25*y)]
      apply mul_le_mul_of_nonneg_left _ (hk₀ x)
      rw [inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_right ht' (show 0 ≤ 25*y by positivity)]
    rw [integral_div] at HI
    nth_rw 1 [hwt]
    rw [halfPoisson_formula k _ ht]
    calc
      _ ≤ π⁻¹*(A/(25*y)) := mul_le_mul_of_nonneg_left HI (inv_pos.mpr pi_pos).le
      _ = _ := by field_simp
  let V := {w : ℂ | w.im < 0 ∧ ‖w‖ < 100*y}
  have ho : IsOpen V := (isOpen_lt Complex.continuous_im continuous_const).inter
    (isOpen_lt continuous_norm continuous_const)
  have hV : Bornology.IsBounded V := (isBounded_ball (x := (0 : ℂ)) (r := 100*y)).subset
    (fun w hw => mem_ball_zero_iff.mpr hw.2)
  have hcl : closure V ⊆ {w : ℂ | w.im ≤ 0 ∧ ‖w‖ ≤ 100*y} := by
    refine closure_minimal ?_ ((isClosed_le Complex.continuous_im continuous_const).inter
      (isClosed_le continuous_norm continuous_const))
    intro w hw; exact ⟨hw.1.le,hw.2.le⟩
  let v (w : ℂ) := u w + A/(25*π*y)
  have hv : HarmonicOnNhd v V := hu.add (fun _ _ => harmonicAt_const _)
  have hCv : ContinuousOn v (closure V) := (hc.mono (fun _ h => (hcl h).1)).add continuousOn_const
  have hcomp := boundedHarmonicComparison_of_harmonic (halfPoisson_continuous hk Hm).continuousOn
    ((halfPoisson_harmonic hk hk₀ Hm).mono (show V ⊆ {w : ℂ | w.im < 0} from fun _ h => h.1))
  have HH := hcomp V ho hV Subset.rfl v hCv hv (fun w hw => ?_) ⟨0,-y⟩
    (show (⟨0,-y⟩ : ℂ) ∈ V from ⟨neg_lt_zero.mpr hy,by
      have he : (⟨0,-y⟩ : ℂ) = -(y : ℂ)*Complex.I := by apply Complex.ext <;> simp
      simp [he,abs_of_pos hy]; linarith⟩)
  · have hs : (∫ x in Icc (-(2*y)) (2*y), u (x : ℂ)) ≤ A := by
      calc
        _ = ∫ x in Icc (-(2*y)) (2*y), k x := by
          apply setIntegral_congr_fun measurableSet_Icc
          intro x hx
          have hd : |x| ≤ 2*y := abs_le.mpr hx
          have hφ := φ.one_of_mem_closedBall (x := x) (by simpa [φ,mem_closedBall,Real.dist_eq] using hd)
          simp [k,hφ,max_eq_right (hn (x : ℂ) le_rfl (by simpa using hd.trans (by linarith)))]
        _ ≤ _ := setIntegral_le_integral hki (ae_of_all _ hk₀)
    change halfPoisson k ⟨0,-y⟩ ≤ u ⟨0,-y⟩ + A/(25*π*y) at HH
    have H := hcenter.trans HH
    field_simp [Real.pi_ne_zero,hy.ne'] at H
    have H' := hn (⟨0,-y⟩ : ℂ) (by change -y ≤ 0; linarith) (by
      have he : (⟨0,-y⟩ : ℂ) = -(y : ℂ)*Complex.I := by apply Complex.ext <;> simp
      rw [he]; simp [abs_of_pos hy]; linarith)
    linarith [mul_nonneg (mul_nonneg Real.pi_pos.le hy.le) H']
  · have ⟨hi,hr⟩ := hcl (frontier_subset_closure hw)
    change halfPoisson k w ≤ u w + A/(25*π*y)
    rcases lt_or_eq_of_le hi with h | h
    · have hnot := (ho.frontier_eq ▸ hw : w ∈ closure V \ V).2
      have hr' := hr.eq_of_not_lt (fun hh => hnot ⟨h,hh⟩)
      linarith [houter w hr' hi, hn w hi hr]
    · have he : w = (w.re : ℂ) := Complex.ext rfl (by simpa using h)
      rw [he,halfPoisson_real]
      have hw₀ : 0 ≤ u (w.re : ℂ) := he ▸ hn w hi hr
      have hkw : k w.re ≤ u (w.re : ℂ) := by
        simp only [k,max_eq_right hw₀]
        simpa using mul_le_mul_of_nonneg_right φ.le_one hw₀
      linarith [div_nonneg hA (show 0 ≤ 25*π*y by positivity)]

end Muskat.Proof
