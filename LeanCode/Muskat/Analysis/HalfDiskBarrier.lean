module

public import Muskat.Analysis.HalfplanePoisson
public import Muskat.One.ObstacleComparison

@[expose] public section

/-! # A harmonic polynomial majorant in a boundary half-disk -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped Topology ContDiff Laplacian
namespace Muskat.Proof

def halfDiskPoly (x d s : ℝ) (z : ℂ) :=
  s/d^2 * ((z-(x:ℂ))^2).re - (2*s/d)*z.im

theorem halfDiskPoly_harmonic (x d s : ℝ) : HarmonicOnNhd (halfDiskPoly x d s) univ := by
  intro z _
  have hc : AnalyticAt ℂ (fun w : ℂ => (w-(x:ℂ))^2) z := by fun_prop
  exact (hc.harmonicAt_re.const_smul (c := s/d^2)).sub
    ((analyticAt_id (𝕜 := ℂ) (z := z)).harmonicAt_im.const_smul (c := 2*s/d))

theorem polynomial_identity (x d s : ℝ) (z : ℂ) (hd : 0 < d) :
    halfDiskPoly x d s z * d^2 =
      s*(‖z-(x:ℂ)‖^2 - 2*z.im^2 - 2*d*z.im) := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [halfDiskPoly,pow_two,Complex.mul_re,Complex.sub_im,Complex.ofReal_im,sub_zero]
  field_simp [hd.ne']; ring

/-- On the diameter use the actual trace and on the semicircle use the
uniform height bound. A zero pin inside the half-disk is allowed. -/
theorem halfDisk_poisson_upper {w : ℂ → ℝ} {k : ℝ → ℝ} {x d s : ℝ}
    (hd : 0 < d) (hs : 0 ≤ s) (cw : Continuous w) (ck : Continuous k)
    (hk : ∀ t, k t ∈ Icc 0 s) (hw : ∀ z, w z ≤ s)
    (ht : ∀ u : ℝ, ‖(u:ℂ)-(x:ℂ)‖ ≤ d → w u = k u)
    (har : ∀ z : ℂ, ‖z-(x:ℂ)‖ < d → z.im < 0 → 0 < w z → HarmonicAt w z)
    {y : ℝ} (hy : 0 < y) (hyd : y < d) :
    w ⟨x,-y⟩ ≤ halfPoisson k ⟨x,-y⟩ + (2*s/d)*y := by
  let U := ball (x:ℂ) d ∩ {z : ℂ | z.im < 0}
  let P := halfPoisson k
  let B := halfDiskPoly x d s
  have ho : IsOpen U := isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hc : Continuous P := halfPoisson_continuous ck (fun t => (abs_of_nonneg (hk t).1) ▸ (hk t).2)
  have hp (z : ℂ) : 0 ≤ P z := mul_nonneg (by positivity : 0 ≤ π⁻¹)
    (integral_nonneg (fun v => mul_nonneg (hk _).1 (by positivity)))
  have hpH := halfPoisson_harmonic ck (fun t => (hk t).1) (fun t => (abs_of_nonneg (hk t).1) ▸ (hk t).2)
  have hbH := halfDiskPoly_harmonic x d s
  have cb : Continuous B := continuous_iff_continuousAt.mpr fun z => (hbH z trivial).1.continuousAt
  have hcl : closure U ⊆ closedBall (x:ℂ) d ∩ {z : ℂ | z.im ≤ 0} := by
    refine closure_minimal ?_ ?_
    · exact fun z hz => ⟨ball_subset_closedBall hz.1,le_of_lt (show z.im < 0 from hz.2)⟩
    exact isClosed_closedBall.inter (isClosed_le Complex.continuous_im continuous_const)
  have hB (z : ℂ) (hdz : ‖z-(x:ℂ)‖ ≤ d) (hz : z.im ≤ 0) : 0 ≤ B z := by
    have him := Complex.abs_im_le_norm (z-(x:ℂ))
    simp only [Complex.sub_im,Complex.ofReal_im,sub_zero] at him
    have h₁ : z.im^2 ≤ ‖z-(x:ℂ)‖^2 := sq_le_sq.mpr (by simpa only [abs_norm] using him)
    have h₂ : -z.im ≤ d := (neg_le_abs _).trans (him.trans hdz)
    have hq : 0 ≤ ‖z-(x:ℂ)‖^2 - 2*z.im^2 - 2*d*z.im := by
      nlinarith [mul_nonneg (neg_nonneg.mpr hz) (show 0 ≤ d+z.im by linarith)]
    apply nonneg_of_mul_nonneg_left (b := d^2) _ (sq_pos_of_pos hd)
    exact (polynomial_identity x d s z hd).symm ▸ mul_nonneg hs hq
  let f := w-(P+B)
  have H := weak_bounded_comparison ho (isBounded_ball.subset (inter_subset_left (s := ball (x:ℂ) d))) (w := f)
    (cw.sub (hc.add cb)).continuousOn (by
      let V := U ∩ {z | 0 < f z}
      have hopen : IsOpen V := ho.inter (isOpen_lt continuous_const (cw.sub (hc.add cb)))
      apply (weakLap_zero_of_harmonic hopen ?_).subharmonic (Eventually.of_forall fun _ => le_rfl)
      intro z hz
      have hh := hz.2
      change 0 < w z-(P z+B z) at hh
      have hball := mem_ball_iff_norm.mp hz.1.1
      exact (har z hball hz.1.2 (by linarith [hp z,hB z hball.le hz.1.2.le])).sub
        ((hpH z hz.1.2).add (hbH z trivial))) (by
      intro z hz
      obtain ⟨hball,hlo⟩ := hcl (frontier_subset_closure hz)
      have hd' := mem_closedBall_iff_norm.mp hball
      change z.im ≤ 0 at hlo
      change w z-(P z+B z) ≤ 0
      by_cases him : z.im = 0
      · have he : z = (z.re:ℂ) := by apply Complex.ext <;> simp [him]
        have hwt : w z = P z := by
          rw [he,ht _ (he ▸ hd'),show P (z.re:ℂ)=k z.re from halfPoisson_real k z.re]
        linarith [hB z hd' hlo]
      · have hn := (ho.frontier_eq ▸ hz : z ∈ closure U \ U).2
        have hR : ‖z-(x:ℂ)‖ = d := hd'.eq_of_not_lt (fun hh => hn ⟨mem_ball_iff_norm.mpr hh,lt_of_le_of_ne hlo him⟩)
        have him' := Complex.abs_im_le_norm (z-(x:ℂ))
        simp only [Complex.sub_im,Complex.ofReal_im,sub_zero,hR] at him'
        have ht' : 0 ≤ -2*z.im*(d+z.im) := mul_nonneg (by linarith) (by linarith [neg_le_abs z.im])
        have HH := polynomial_identity x d s z hd
        rw [hR] at HH
        have hB' : s ≤ B z := by
          apply (mul_le_mul_iff_left₀ (sq_pos_of_pos hd)).mp
          change s*d^2 ≤ halfDiskPoly x d s z * d^2
          rw [HH]; exact mul_le_mul_of_nonneg_left (by nlinarith) hs
        linarith [hw z,hp z])
  have hz : (⟨x,-y⟩ : ℂ) ∈ U := by
    constructor
    · rw [mem_ball_iff_norm,show (⟨x,-y⟩ : ℂ)-(x:ℂ) = -(y:ℂ)*Complex.I by apply Complex.ext <;> simp]
      simpa [abs_of_pos hy] using hyd
    · exact neg_lt_zero.mpr hy
  have hfinal := H _ hz
  change w ⟨x,-y⟩ - (P ⟨x,-y⟩ + B ⟨x,-y⟩) ≤ 0 at hfinal
  have hval : B ⟨x,-y⟩ ≤ (2*s/d)*y := by
    simp only [B,halfDiskPoly,pow_two,Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,
      sub_self,zero_mul,sub_zero,neg_mul,mul_neg,neg_neg,zero_sub,sub_neg_eq_add]
    nlinarith [mul_nonneg (div_nonneg hs (mul_self_nonneg d)) (sq_nonneg y)]
  change w ⟨x,-y⟩ ≤ P ⟨x,-y⟩ + (2*s/d)*y
  linarith

end Muskat.Proof
