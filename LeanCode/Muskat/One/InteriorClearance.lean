module

public import Muskat.One.InteriorDistortion
public import Muskat.Analysis.BoundaryDerivative

@[expose] public section

/-! Quantitative clearance of non-tangential parameter points and of reflected far edges. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof

theorem harmonic_disk_step {h : ℂ → ℝ} {w c : ℂ} {R : ℝ} (hR : 0 < R)
    (hu : HarmonicOnNhd h (closedBall c R)) (hn : ∀ z ∈ closedBall c R, 0 ≤ h z)
    (hd : dist w c ≤ R/2) : h c ≤ 3*h w := by
  have H := harmonic_disk_lower hR hu (fun z hz => hn z (sphere_subset_closedBall hz))
    (mem_ball.mpr (hd.trans_lt (half_lt_self hR)))
  have hh : 1/3 ≤ (R-dist w c)/(R+dist w c) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  linarith [mul_le_mul_of_nonneg_right hh (hn c (mem_closedBall_self hR.le))]

/-- At every non-tangential point the value of a positive harmonic function
is comparable from below to its value on the central ray at the same scale. -/
theorem nontangential_harnack {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ B > 0, ∀ {h : ℂ → ℝ}, HarmonicOnNhd h {w | w.im < 0} →
      (∀ w : ℂ, w.im < 0 → 0 ≤ h w) → ∀ {y : ℝ}, 0 < y → ∀ z : ℂ, ‖z‖ ≤ y →
      η*y ≤ -z.im → h (-(y:ℂ)*Complex.I) ≤ B*h z := by
  obtain ⟨N,hN⟩ := exists_nat_gt (8/η)
  have hnR : 0 < (N : ℝ) := (div_pos (by norm_num) hη).trans hN
  refine ⟨3^N,pow_pos (by norm_num) _,?_⟩
  intro h hu hn y hy z hzr hzi
  let c := -(y:ℂ)*Complex.I
  let P (n : ℕ) := c + ((n : ℝ)/(N : ℝ)) • (z-c)
  have hc : ‖c‖ = y := by simp [c,abs_of_pos hy]
  have hci : c.im = -y := by simp [c]
  have hstep (n : ℕ) : dist (P (n+1)) (P n) ≤ (η*y/2)/2 := by
    have H : P (n+1)-P n = (1/(N:ℝ)) • (z-c) := by
      simp only [P,Nat.cast_succ,add_div,add_smul]; abel
    rw [dist_eq_norm,H,norm_smul,Real.norm_eq_abs,abs_of_pos (one_div_pos.mpr hnR)]
    rw [one_div_mul_eq_div,div_le_iff₀ hnR]
    have hlen := norm_sub_le z c
    rw [hc] at hlen
    nlinarith [mul_le_mul_of_nonneg_right ((div_lt_iff₀ hη).mp hN).le hy.le]
  have hclear (n : ℕ) (hn' : n ≤ N) : closedBall (P n) (η*y/2) ⊆ {w : ℂ | w.im < 0} := by
    intro w hw
    have a₀ : 0 ≤ (n:ℝ)/(N:ℝ) := by positivity
    have a₁ : (n:ℝ)/(N:ℝ) ≤ 1 := (div_le_one hnR).mpr (by exact_mod_cast hn')
    have him : (P n).im = (1-(n:ℝ)/(N:ℝ))*c.im+((n:ℝ)/(N:ℝ))*z.im := by
      dsimp [P]; simp [Complex.real_smul,Complex.mul_im]; ring
    have hi := ((le_abs_self (w-P n).im).trans (Complex.abs_im_le_norm _)).trans (mem_closedBall_iff_norm.mp hw)
    change w.im < 0
    rw [Complex.sub_im,him,hci] at hi
    have hcy : η*y ≤ y := by nlinarith [mul_le_mul_of_nonneg_right hη1 hy.le]
    nlinarith [mul_le_mul_of_nonneg_right hcy (sub_nonneg.mpr a₁),
      mul_le_mul_of_nonneg_right hzi a₀, mul_pos hη hy]
  have hbd : ∀ n : ℕ, n ≤ N → h c ≤ 3^n*h (P n) := by
    intro n
    induction n with
    | zero => intro _; simp [P]
    | succ n ih =>
      intro hN'
      have hn' := Nat.le_trans (Nat.le_succ n) hN'
      have H := harmonic_disk_step (by positivity : 0 < η*y/2) (hu.mono (hclear n hn'))
        (fun w hw => hn w (hclear n hn' hw)) (hstep n)
      exact (ih hn').trans ((mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (3:ℝ)^n)).trans_eq (by rw [pow_succ]; ring))
  simpa only [P,div_self hnR.ne',one_smul,add_sub_cancel] using hbd N le_rfl

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- The graph clearance controls depth times the derivative at every parameter
point, without any smoothness assumption on the boundary. -/
theorem physical_clearance_of_derivative {z : ℂ} (hz : z.im < 0)
    (hmap : BijOn C.F {w | w.im < 0} (below g)) :
    (-z.im/12)*(deriv C.F z).re ≤ g (C.F z).re-(C.F z).im := by
  let t := -z.im
  have ht : 0 < t := neg_pos.mpr hz
  have hB : closedBall z (t/2) ⊆ {w : ℂ | w.im < 0} := by
    intro w hw
    have H := (le_abs_self (w-z).im).trans ((Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hw))
    rw [Complex.sub_im] at H
    change w.im < 0
    dsimp [t] at H; linarith
  have hu : HarmonicOnNhd (fun w => (deriv C.F w).re) (closedBall z (t/2)) :=
    fun w hw => (C.analytic.deriv _ (hB hw)).harmonicAt_re
  have low (v : ℂ) (hv : v ∈ sphere z (t/4)) :
      (t/12)*(deriv C.F z).re ≤ ‖C.F v-C.F z‖ := by
    let d := v-z
    have hd : ‖d‖ = t/4 := mem_sphere_iff_norm.mp hv
    have hdn : d ≠ 0 := norm_ne_zero_iff.mp (hd.trans_ne (by linarith))
    let l (s : ℝ) := z+s•d
    let h (s : ℝ) := ((C.F (l s)-C.F z)/d).re
    have hc : Continuous h := by dsimp [h,l]; fun_prop
    have hl (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : dist (l s) z ≤ t/4 := by
      change dist (z+s•d) z ≤ _
      rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1,hd]
      nlinarith [mul_le_mul_of_nonneg_right hs.2.le ht.le]
    have dH (s : ℝ) (hs : s ∈ Ioo (0:ℝ) 1) : HasDerivAt h (deriv C.F (l s)).re s := by
      have hw : l s ∈ closedBall z (t/2) := mem_closedBall.mpr ((hl s hs).trans (by linarith))
      have H := (hasDerivAt_on_complex_line (a := z) (v := d) (t := s) (C.analytic _ (hB hw)).differentiableAt.hasDerivAt)
      have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s ((H.sub_const (C.F z)).div_const d)
      simpa [h,l,Function.comp_def,hdn] using hh
    obtain ⟨s,hs,He⟩ := exists_hasDerivAt_eq_slope h (fun s => (deriv C.F (l s)).re) zero_lt_one hc.continuousOn dH
    have hD := harmonic_disk_step (half_pos ht) hu (fun w hw => (C.deriv_re w (hB hw)).le) (w := l s)
      (by linarith [hl s hs])
    have e₀ : h 0 = 0 := by simp [h,l]
    have e₁ : h 1 = ((C.F v-C.F z)/d).re := by simp [h,l,d]
    rw [e₀,e₁,sub_zero,sub_zero,div_one] at He
    rw [He] at hD
    have hbnd := (le_abs_self ((C.F v-C.F z)/d).re).trans (Complex.abs_re_le_norm _)
    rw [norm_div,hd] at hbnd
    have HH : (deriv C.F z).re/3 ≤ ‖C.F v-C.F z‖/(t/4) := by linarith
    nlinarith [(le_div_iff₀ (by positivity : 0 < t/4)).mp HH]
  let q := apex g (C.F z).re
  let Z (s : ℝ) := C.F.symm (C.F z + s • (q-C.F z))
  have hZ : Continuous Z := C.F.symm.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))
  have h₀ : Z 0 = z := by simp [Z]
  have h₁ : Z 1 = C.F.symm q := by simp [Z]
  have hnot : ¬ (C.F.symm q).im < 0 := fun h =>
    (lt_irrefl (g (C.F z).re)) (show q ∈ below g from C.F.apply_symm_apply q ▸ hmap.mapsTo h)
  have hdist : t ≤ dist (Z 1) z := by
    rw [h₁,dist_eq_norm]
    have H := (le_abs_self (C.F.symm q-z).im).trans (Complex.abs_im_le_norm _)
    rw [Complex.sub_im] at H
    dsimp [t]; linarith
  have hc : ContinuousOn (fun s : ℝ => dist (Z s) z) (Icc 0 1) := (hZ.dist continuous_const).continuousOn
  obtain ⟨s,hs,he⟩ := intermediate_value_Icc zero_le_one hc
    (show t/4 ∈ Icc (dist (Z 0) z) (dist (Z 1) z) from ⟨by rw [h₀,dist_self]; positivity,by linarith⟩)
  have H := low (Z s) (mem_sphere.mpr he)
  change _ ≤ ‖C.F (C.F.symm _) - C.F z‖ at H
  rw [C.F.apply_symm_apply,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.1] at H
  have hgap : ‖q-C.F z‖ = g (C.F z).re - (C.F z).im := by
    have HE : q-C.F z = ((g (C.F z).re-(C.F z).im : ℝ):ℂ)*Complex.I := by
      apply Complex.ext <;> simp [q,apex]
    rw [HE,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one,
      abs_of_nonneg (sub_nonneg.mpr (le_of_lt (hmap.mapsTo hz) : (C.F z).im ≤ g (C.F z).re))]
  exact H.trans ((mul_le_of_le_one_left (norm_nonneg _) hs.2).trans_eq hgap)

end CornerChart
end Muskat.Proof
