module

public import Muskat.One.SampleGeometry
public import Muskat.One.Growth

@[expose] public section

/-! Harnack comparison of physical vertical samples and the pressure ray. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal

namespace Muskat.Proof

theorem harmonic_half_disk_le {u : ℂ → ℝ} (hc : Continuous u) (hn : ∀ z, 0 ≤ u z)
    {c z : ℂ} {r : ℝ} (hr : 0 < r) (hz : dist z c ≤ r/2)
    (hu : HarmonicOnNhd u (closedBall c r)) : u z ≤ 4*u c := by
  have H := poissonIntegral_le_four_average hr hz hc hn
  change circleAverage (poissonKernel c z • u) c r ≤ _ at H
  rwa [hu.circleAverage_poissonKernel_smul (mem_ball.mpr (hz.trans_lt (half_lt_self hr))),
    HarmonicOnNhd.circleAverage_eq (f := u) (by rwa [abs_of_pos hr])] at H

theorem disk_in_below {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) (c : ℂ) {d : ℝ}
    (hd : (1+L)*d < g c.re - c.im) : closedBall c d ⊆ below g := by
  intro w hw
  have h := mem_closedBall_iff_norm.mp hw
  have hI := ((le_abs_self (w-c).im).trans (Complex.abs_im_le_norm _)).trans h
  have hR := (Complex.abs_re_le_norm (w-c)).trans h
  have hG := hg.dist_le_mul c.re w.re
  rw [Complex.sub_re] at hR
  rw [Complex.sub_im] at hI
  simp only [Real.dist_eq,abs_sub_comm c.re] at hG
  change w.im < g w.re
  linarith [le_abs_self (g c.re-g w.re),mul_le_mul_of_nonneg_left hR L.coe_nonneg]

/-- At every point with clearance at least k r, a downward displacement M r
costs a bounded factor independent of r. -/
theorem uniform_vertical_harnack_chain {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ (u : ℂ → ℝ), Continuous u → (∀ z, 0 ≤ u z) → HarmonicOnNhd u (below g) →
      ∀ {r : ℝ}, 0 < r → ∀ z : ℂ, k*r ≤ g z.re-z.im → u (sample z (M*r)) ≤ B*u z := by
  let d := k/(2*(1+L : ℝ))
  have hd : 0 < d := by dsimp [d]; positivity
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M/d)
  have hnR : 0 < (N : ℝ) := (div_nonneg (by positivity) hd.le).trans_lt hN
  have hstep : M/(N : ℝ) ≤ d/2 := by
    rw [div_le_iff₀ hnR]
    linarith [(div_lt_iff₀ hd).mp hN]
  refine ⟨4^N,pow_pos (by norm_num) _,?_⟩
  intro u hc hn hu r hr z hz
  let s := M/(N : ℝ)*r
  have hs : 0 ≤ s := mul_nonneg (div_nonneg hM hnR.le) hr.le
  let P (n : ℕ) := sample z (n*s)
  have hPc (n : ℕ) : closedBall (P n) (d*r) ⊆ below g := by
    apply disk_in_below hg
    change (1+↑L)*(d*r) < g (P n).re - (P n).im
    simp only [P,sample,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,
      Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re]
    dsimp [d]
    have H : (1+(L : ℝ))*(k/(2*(1+L))*r) = k*r/2 := by field_simp
    rw [H]
    linarith [mul_nonneg (a := (n : ℝ)) (by positivity) hs, mul_pos hk hr]
  have hbound : ∀ n : ℕ, u (P n) ≤ 4^n*u z := by
    intro n
    induction n with
    | zero => simp [P,sample]
    | succ n ih =>
      have hdist : dist (P (n+1)) (P n) = s := by
        have E : P (n+1)-P n = -(s : ℂ)*Complex.I := by dsimp [P,sample]; push_cast; ring
        rw [dist_eq_norm,E,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hs,Complex.norm_I,mul_one]
      have h := harmonic_half_disk_le hc hn (mul_pos hd hr)
        (z := P (n+1)) (c := P n) (by rw [hdist]; dsimp [s]; nlinarith [mul_le_mul_of_nonneg_right hstep hr.le])
        (hu.mono (hPc n))
      rw [pow_succ]
      nlinarith
  have HE : (N : ℝ)*s = M*r := by dsimp [s]; field_simp
  simpa only [P,HE] using hbound N

theorem vertical_harnack_chain {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    {u : ℂ → ℝ} (hc : Continuous u) (hn : ∀ z, 0 ≤ u z) (hu : HarmonicOnNhd u (below g))
    {k M : ℝ} (hk : 0 < k) (hM : 0 ≤ M) :
    ∃ B > 0, ∀ {r : ℝ}, 0 < r → ∀ z : ℂ, k*r ≤ g z.re-z.im → u (sample z (M*r)) ≤ B*u z := by
  obtain ⟨B,hB,H⟩ := uniform_vertical_harnack_chain hg hk hM
  exact ⟨B,hB,H u hc hn hu⟩

namespace CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- The constants in the vertical comparison are uniform over all nonnegative
harmonic fields with the upward cone monotonicity of the flow. -/
theorem vertical_ray_comparison {mL mR : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hs : InitialSides g x₀ mL mR) :
    ∃ k > 0, ∃ K > 0, ∃ r > 0, ∀ (p : ℂ → ℝ), Continuous p → (∀ z, 0 ≤ p z) →
      HarmonicOnNhd p (below g) → (∀ e : ℂ, L*|e.re| ≤ e.im → ∀ z, p (z+e) ≤ p z) →
      ∀ y : ℝ, 0 < y → y ≤ r →
        k*p (pressureRay C.F y) ≤ p (sample (apex g x₀) (C.rayDepth y)) ∧
        p (sample (apex g x₀) (C.rayDepth y)) ≤ K*p (pressureRay C.F y) := by
  obtain ⟨c,hc,r,hr,hgap⟩ := C.ray_clearance hg.continuous hs
  obtain ⟨B,hB,hchain⟩ := uniform_vertical_harnack_chain hg hc L.coe_nonneg
  let a := (1+(C.slopeBound : ℝ))⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨A,hA,hchain'⟩ := uniform_vertical_harnack_chain hg ha L.coe_nonneg
  refine ⟨1/A,one_div_pos.mpr hA,B,hB,r,hr,?_⟩
  intro p hpc hpn hph hconeField y hy hyr
  let z := pressureRay C.F y
  let w := sample (apex g x₀) (C.rayDepth y)
  let R := C.rayRadius y
  have hR : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have hwim : w.im = z.im := by simp [z,w,sample,apex,rayDepth,C.tip,pressureRay]
  have hwre : w.re = x₀ := by simp [w,sample,apex]
  have hx : |z.re-x₀| ≤ R := by
    simpa [R,rayRadius,z,pressureRay,C.tip,apex] using (Complex.abs_re_le_norm (z-C.F 0))
  have hb' (q v : ℂ) (him : q.im = v.im) (h : |q.re-v.re| ≤ R) :
      p q ≤ p (sample v (L*R)) := by
    let e := q-sample v (L*R)
    have hcone : L * |e.re| ≤ e.im := by
      simp only [e,sample,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,
        Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re,him,sub_sub_cancel]
      exact mul_le_mul_of_nonneg_left h L.coe_nonneg
    simpa [e] using hconeField e hcone (sample v (L*R))
  have hzw := hb' z w hwim.symm (hwre ▸ hx)
  have hwz := hb' w z hwim (by rw [hwre,abs_sub_comm]; exact hx)
  have hd : a*R ≤ g w.re-w.im := by
    rw [hwre,hwim]
    have hh := C.rayRadius_bounds hy |>.2
    have H0 : C.rayDepth y = g x₀ - z.im := by simp [rayDepth,C.tip,apex,z,pressureRay]
    dsimp only [a]
    rw [inv_mul_eq_div,div_le_iff₀ (by positivity),← H0, mul_comm]
    exact hh
  have h1 := hzw.trans (hchain' p hpc hpn hph hR w hd)
  have h2 := hwz.trans (hchain p hpc hpn hph hR z (hgap y hy hyr))
  exact ⟨by rw [one_div_mul_eq_div,div_le_iff₀ hA]; simpa [mul_comm] using h1,h2⟩

/-- For the normalized pressure, sampling vertically at the depth of the pressure
ray gives pressure comparable to the parameter y. -/
theorem vertical_ray_pressure {mL mR H : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hb : ∀ x, |g x| ≤ H) (hs : InitialSides g x₀ mL mR) {p : ℂ → ℝ} (hp : IsPressure p (below g))
    (hP : ∀ z : ℂ, z.im < 0 → p (C.F z) = -z.im) :
    ∃ k > 0, ∃ K > 0, ∃ r > 0, ∀ y : ℝ, 0 < y → y ≤ r →
      k*y ≤ p (sample (apex g x₀) (C.rayDepth y)) ∧ p (sample (apex g x₀) (C.rayDepth y)) ≤ K*y := by
  obtain ⟨k,hk,K,hK,r,hr,H⟩ := C.vertical_ray_comparison hg hs
  refine ⟨k,hk,K,hK,r,hr,?_⟩
  intro y hy hyr
  have H' := H p hp.1 (pressure_nonneg hp) hp.2.1
    (pressure_cone_antitone hg (fun x => (abs_le.mp (hb x)).2) hp) y hy hyr
  have hpy : p (pressureRay C.F y) = y := by simpa [pressureRay] using hP (-(y:ℂ)*Complex.I) (by simpa)
  simpa only [hpy] using H'

end CornerChart
end Muskat.Proof
