module

public import Muskat.Analysis.Comparison

@[expose] public section

/-! # Maximum principle in a sublinear graph envelope

On disks of radius `N³`, a subsolution of growth `O(N²)` whose positive region
stays under a line at height `o(N³)` vanishes. The comparison uses a harmonic
quadratic on a disk and iterates a strict contraction of the outer data.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology

namespace Muskat.Proof

def cap (v : ℂ) : ℝ := 4/4096 - 2*v.im + (v^2).re

theorem cap_formula (v : ℂ) : cap v = 4/4096-2*v.im+v.re^2-v.im^2 := by
  simp [cap,pow_two,Complex.mul_re]; ring

theorem cap_nonneg {v : ℂ} (hv : ‖v‖ ≤ 1) (hi : v.im ≤ 1/4096) : 0 ≤ cap v := by
  have him := (abs_le.mp (v.abs_im_le_norm.trans hv)).1
  rw [cap_formula]
  rcases le_or_gt v.im 0 with h | h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v.im+1 by linarith) h,sq_nonneg v.re]
  · nlinarith [mul_nonneg h.le (show 0 ≤ 1-v.im by linarith),sq_nonneg v.re]

theorem cap_outer {v : ℂ} (hv : ‖v‖ = 1) (hi : v.im ≤ 1/4096) : 1 ≤ cap v := by
  have he := Complex.sq_norm v
  rw [hv,Complex.normSq_apply] at he
  have him := (abs_le.mp (v.abs_im_le_norm.trans hv.le)).1
  rw [cap_formula]
  rcases le_or_gt v.im 0 with h | h
  · nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ v.im+1 by linarith) h]
  · nlinarith [mul_nonneg h.le (show 0 ≤ 1-v.im by linarith)]

theorem cap_inner {v : ℂ} (hv : ‖v‖ ≤ 1/4096) : cap v ≤ 1/512 := by
  have h := (abs_le.mp (v.abs_im_le_norm.trans hv)).1
  have he := sq_le_sq.mpr (by simpa using v.abs_re_le_norm.trans hv : |v.re| ≤ |(1/4096:ℝ)|)
  rw [cap_formula]
  nlinarith [sq_nonneg v.im]

/-- The spatial variable `Z` can be any holomorphic affine coordinate with
bounded inverse images of disks. The source and weak subharmonicity stay in
the original coordinates. -/
theorem sublinear_envelope_maximum (Z : ℂ → ℂ) (hZ : AnalyticOnNhd ℂ Z univ)
    (hprop : ∀ R : ℝ, Bornology.IsBounded (Z ⁻¹' ball 0 R)) {f : ℂ → ℝ} (cf : Continuous f)
    (hw : WeakSubharmonic {z | 0 < f z} f) {C T : ℝ} (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hg : ∀ N ≥ T, ∀ z, ‖Z z‖ ≤ N^3 → f z ≤ C*N^2)
    (hline : ∀ N ≥ T, ∀ z ∈ closure {z | 0 < f z}, ‖Z z‖ ≤ N^3 → (Z z).im ≤ N^3/4096) :
    ∀ z, f z ≤ 0 := by
  let U := {z | 0 < f z}
  have O : IsOpen U := isOpen_lt continuous_const cf
  have cz : Continuous Z := continuousOn_univ.mp hZ.continuousOn
  have improve (N : ℝ) (hN : T ≤ N) (M : ℝ) (hM : 0 ≤ M) (hbound : ∀ z, ‖Z z‖ ≤ N^3 → f z ≤ M) :
      ∀ z, ‖Z z‖ ≤ N^3/4096 → f z ≤ M/512 := by
    let R := N^3
    have hN0 : 0 < N := zero_lt_one.trans_le (hT.trans hN)
    have hR : 0 < R := pow_pos hN0 3
    let p (z : ℂ) := ((R⁻¹:ℝ):ℂ) * Z z
    let V := Z ⁻¹' ball 0 R
    let W := U ∩ V
    have hV : IsOpen V := isOpen_ball.preimage cz
    have ha (z : ℂ) : AnalyticAt ℂ p z := analyticAt_const.mul (hZ z (mem_univ _))
    have hn (z : ℂ) : ‖p z‖ = ‖Z z‖/R := by simp [p,abs_of_pos hR,div_eq_inv_mul]
    have him (z : ℂ) : (p z).im = (Z z).im/R := by simp only [p,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,div_eq_inv_mul]
    have hb : HarmonicOnNhd (fun z => M*cap (p z)) W := by
      intro z _
      exact (((harmonicAt_const (4/4096:ℝ)).sub ((ha z).harmonicAt_im.const_smul (c := (2:ℝ)))).add
        ((ha z).pow 2).harmonicAt_re).const_smul (c := M)
    have cB : Continuous (fun z => M*cap (p z)) := by dsimp [cap,p]; fun_prop
    have hcl : closure V ⊆ {z | ‖Z z‖ ≤ R} :=
      (isClosed_le cz.norm continuous_const).closure_subset_iff.mpr (fun z hz => (mem_ball_zero_iff.mp hz).le)
    have hfront (z : ℂ) (hz : z ∈ frontier W) : f z ≤ M*cap (p z) := by
      rcases frontier_inter_subset U V hz with h | h
      · have hbnd := hcl h.2
        change ‖Z z‖ ≤ R at hbnd
        have hm := hline N hN z (frontier_subset_closure h.1) hbnd
        have hh := cap_nonneg (v := p z) (by rwa [hn,div_le_one hR]) (by rw [him,div_le_iff₀ hR]; linarith)
        exact (le_of_not_gt (O.frontier_eq ▸ h.1 : z ∈ closure U \ U).2).trans (mul_nonneg hM hh)
      · have hc : ‖Z z‖ = R := le_antisymm (hcl (frontier_subset_closure h.2)) (le_of_not_gt (fun hl =>
          ((hV.frontier_eq ▸ h.2 : z ∈ closure V \ V).2) (mem_ball_zero_iff.mpr hl)))
        have hm := hline N hN z h.1 hc.le
        have hh := cap_outer (v := p z) (by rw [hn,hc,div_self hR.ne']) (by rw [him,div_le_iff₀ hR]; linarith)
        exact (hbound z hc.le).trans (by linarith [mul_le_mul_of_nonneg_left hh hM])
    have hc := boundedHarmonicComparison_of_weakSubharmonic cf.continuousOn hw W (O.inter hV)
      ((hprop R).subset inter_subset_right) inter_subset_left _ cB.continuousOn hb hfront
    intro z hz
    by_cases hp : z ∈ U
    · have hsmall : ‖p z‖ ≤ 1/4096 := by rw [hn,div_le_iff₀ hR]; change ‖Z z‖ ≤ R/4096 at hz; linarith
      have hin : z ∈ V := mem_ball_zero_iff.mpr (by change ‖Z z‖ ≤ R/4096 at hz; linarith)
      have H := hc z ⟨hp,hin⟩
      linarith [mul_le_mul_of_nonneg_left (cap_inner hsmall) hM]
    · exact (le_of_not_gt hp).trans (by positivity)
  have induct (k : ℕ) : ∀ N ≥ T, ∀ z, ‖Z z‖ ≤ N^3 → f z ≤ C*N^2*(1/2:ℝ)^k := by
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      intro N hN z hz
      have hn := hT.trans hN
      have hn' : T ≤ 16*N := by linarith
      have h := improve (16*N) hn' (C*(16*N)^2*(1/2:ℝ)^k) (by positivity) (ih _ hn') z
        (by convert hz using 1; ring)
      rw [pow_succ]
      convert h using 1; ring
  intro z
  let N := max T (‖Z z‖+1)
  have ht := le_max_left T (‖Z z‖+1)
  have h1 : 1 ≤ N := hT.trans ht
  have hz : ‖Z z‖ ≤ N^3 := by nlinarith [le_max_right T (‖Z z‖+1),mul_le_mul_of_nonneg_right h1 (sq_nonneg N),one_le_pow₀ h1 (n := 2)]
  have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul (C*N^2)
  exact ge_of_tendsto (by simpa using htend : Tendsto (fun k : ℕ => C*N^2*(1/2:ℝ)^k) atTop (𝓝 0))
    (Eventually.of_forall fun k => induct k N ht z hz)

end Muskat.Proof
