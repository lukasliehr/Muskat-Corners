module

public import Muskat.One.PinnedRegularity
public import Muskat.One.AnnularCap

@[expose] public section

/-! # The common outer disk and the circular pin -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace Metric
open scoped ENNReal NNReal Topology Distributions ContDiff Laplacian
namespace Muskat.Proof

/-- A negative inner radius gives the unpunctured outer disk. -/
def pinDomain (e : ℝ) : Opens ℂ :=
  ⟨{z | e < ‖z‖ ∧ ‖z‖ < 5/2}, (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)⟩

theorem pinDomain_bounds {e : ℝ} {z : ℂ} (hz : z ∈ closure (↑(pinDomain e) : Set ℂ)) :
    e ≤ ‖z‖ ∧ ‖z‖ ≤ 5/2 :=
  closure_minimal (s := (↑(pinDomain e) : Set ℂ))
    (t := {z : ℂ | e ≤ ‖z‖ ∧ ‖z‖ ≤ 5/2}) (fun _ hx => ⟨hx.1.le,hx.2.le⟩)
    ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)) hz

theorem pinDomain_compact (e : ℝ) : IsCompact (closure (↑(pinDomain e) : Set ℂ)) :=
  (isCompact_closedBall (0 : ℂ) (5/2)).of_isClosed_subset isClosed_closure
    (fun _ hz => mem_closedBall_zero_iff.mpr (pinDomain_bounds hz).2)

theorem pinDomain_frontier {e : ℝ} {z : ℂ} (hz : z ∈ frontier (↑(pinDomain e) : Set ℂ)) :
    ‖z‖ = e ∨ ‖z‖ = 5/2 := by
  obtain ⟨h₁,h₂⟩ := pinDomain_bounds (frontier_subset_closure hz)
  have hn := ((pinDomain e).isOpen.frontier_eq ▸ hz : z ∈ closure (↑(pinDomain e) : Set ℂ) \ ↑(pinDomain e)).2
  by_cases h : e < ‖z‖
  · exact Or.inr (h₂.antisymm (le_of_not_gt (fun h' => hn ⟨h,h'⟩)))
  · exact Or.inl (h₁.antisymm' (le_of_not_gt h))

def coreBump : ContDiffBump (0 : ℂ) := ⟨1/2,1,by norm_num,by norm_num⟩
def outerBump : ContDiffBump (0 : ℂ) := ⟨3,4,by norm_num,by norm_num⟩

/-- Smooth global lift, zero in the core and equal to s at the outer boundary. -/
def capLift (s : ℝ) : 𝓓((⊤ : Opens ℂ),ℝ) :=
  ⟨fun z => s*(1-coreBump z)*outerBump z, (contDiff_const.mul (contDiff_const.sub coreBump.contDiff)).mul outerBump.contDiff,
    outerBump.hasCompactSupport.mul_left,subset_univ _⟩

theorem capLift_range {s : ℝ} (hs : 0 ≤ s) (z : ℂ) : capLift s z ∈ Icc 0 s := by
  change s*(1-coreBump z)*outerBump z ∈ Icc 0 s
  have hn := sub_nonneg.mpr (coreBump.le_one (x := z))
  exact ⟨mul_nonneg (mul_nonneg hs hn) outerBump.nonneg,
    (mul_le_of_le_one_right (mul_nonneg hs hn) outerBump.le_one).trans
      (mul_le_of_le_one_right hs (sub_le_self _ coreBump.nonneg))⟩

theorem capLift_inner (s : ℝ) {z : ℂ} (hz : ‖z‖ ≤ 1/2) : capLift s z = 0 := by
  have h := coreBump.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz)
  simp [capLift,h]

theorem capLift_outer (s : ℝ) {z : ℂ} (hz : ‖z‖ = 5/2) : capLift s z = s := by
  have h₁ := coreBump.zero_of_le_dist (x := z) (by change 1 ≤ dist z 0; rw [dist_zero_right,hz]; norm_num)
  have h₂ := outerBump.one_of_mem_closedBall (x := z)
    (mem_closedBall_zero_iff.mpr (by change ‖z‖ ≤ 3; rw [hz]; norm_num))
  simp [capLift,h₁,h₂]

theorem laplacian_im_sq (z : ℂ) : (Δ (fun w : ℂ => w.im^2)) z = 2 := by
  have D : fderiv ℝ (fun w : ℂ => w.im^2) = fun w => (2*w.im) • Complex.imCLM := by
    funext w
    have H := ((hasDerivAt_pow 2 w.im).comp_hasFDerivAt w (Complex.imCLM.hasFDerivAt (x := w))).fderiv
    simpa [Function.comp_def] using H
  have H := ((Complex.imCLM.hasFDerivAt (x := z)).const_mul 2).smul_const Complex.imCLM
  simp only [laplacian_eq_iteratedFDeriv_complexPlane,iteratedFDeriv_two_apply,D]
  change fderiv ℝ (fun w : ℂ => (2 * Complex.imCLM w) • Complex.imCLM) z 1 1 +
    fderiv ℝ (fun w : ℂ => (2 * Complex.imCLM w) • Complex.imCLM) z Complex.I Complex.I = 2
  rw [H.fderiv]
  change (2 * (1 : ℂ).im) * (1 : ℂ).im + (2 * Complex.I.im) * Complex.I.im = 2
  norm_num

/-- The quadratic minorant has constant Laplacian and the desired outer value. -/
def capQuadratic (s : ℝ) (z : ℂ) := s + (1+s)*(z.re^2+z.im^2-(5/2)^2)

theorem capQuadratic_smooth (s : ℝ) : ContDiff ℝ ∞ (capQuadratic s) := by
  exact contDiff_const.add (contDiff_const.mul
    (((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)).sub contDiff_const))

theorem capQuadratic_laplacian (s : ℝ) (z : ℂ) : (Δ (capQuadratic s)) z = 4*(1+s) := by
  let f := fun z : ℂ => z.re^2
  let g := fun z : ℂ => z.im^2
  have hf : ContDiff ℝ 2 f := Complex.reCLM.contDiff.pow 2
  have hg : ContDiff ℝ 2 g := Complex.imCLM.contDiff.pow 2
  let c : ℂ → ℝ := fun _ => (5/2)^2
  have hc : ContDiff ℝ 2 c := contDiff_const
  have h₁ : Δ f z = 2 := laplacian_re_sq z
  have h₂ : Δ g z = 2 := laplacian_im_sq z
  have h₃ : Δ c z = 0 := (harmonicAt_const _).2.eq_of_nhds
  let d := f+g-c
  have hd : ContDiff ℝ 2 d := (hf.add hg).sub hc
  change (Δ ((fun _ : ℂ => s) + (1+s) • d)) z = _
  have hD : ContDiffAt ℝ 2 ((1+s) • d) z := (hd.const_smul (1+s)).contDiffAt
  rw [ContDiffAt.laplacian_add (contDiffAt_const (c := s)) hD]
  have h₄ : (Δ (fun _ : ℂ => s)) z = 0 := (harmonicAt_const s).2.eq_of_nhds
  rw [h₄]
  rw [laplacian_smul _ hd.contDiffAt]
  change 0 + (1+s)*((Δ (f+g-c)) z) = _
  have hfg : ContDiffAt ℝ 2 (f+g) z := (hf.add hg).contDiffAt
  have he : Δ (f+g-c) z = Δ (f+g) z - Δ c z := hfg.laplacian_sub hc.contDiffAt
  have he' : Δ (f+g) z = Δ f z + Δ g z := hf.contDiffAt.laplacian_add hg.contDiffAt
  rw [he,he',h₁,h₂,h₃]
  ring

theorem capQuadratic_norm (s : ℝ) (z : ℂ) : capQuadratic s z = s+(1+s)*(‖z‖^2-(5/2)^2) := by
  have H := Complex.sq_norm_sub_sq_re z
  unfold capQuadratic
  rw [show z.re^2+z.im^2=‖z‖^2 by linarith]

end Muskat.Proof
