module

public import Mathlib
public import Muskat.Definitions

@[expose] public section

/-! # Smooth domains exhausting a Lipschitz subgraph

The inner domains are images of disks under smooth vertical shears.  The
cofinal form is convenient for prescribing a compact set of boundary data
as well as the released apex in the same Dirichlet test.
-/

set_option autoImplicit false
noncomputable section
open Set Metric
open scoped ContDiff
namespace Muskat.Proof

/-- Adding a height depending only on the real coordinate is a homeomorphism. -/
def verticalShear (g : ℝ → ℝ) (hg : Continuous g) : ℂ ≃ₜ ℂ where
  toFun z := z + (g z.re : ℂ) * Complex.I
  invFun z := z - (g z.re : ℂ) * Complex.I
  left_inv z := by simp
  right_inv z := by simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem hasC2Boundary_ball_zero {R : ℝ} (hR : 0 < R) :
    HasC2Boundary (ball (0 : ℂ) R) := by
  intro z hz
  have hn : ‖z‖ = R := by simpa [frontier_ball _ hR.ne', mem_sphere] using hz
  let ρ : ℂ → ℝ := fun w => ‖w‖ ^ 2 - R ^ 2
  have hd : ContDiff ℝ 2 ρ := (contDiff_norm_sq ℝ).sub contDiff_const
  refine ⟨univ, isOpen_univ, mem_univ _, ρ, hd.contDiffOn, by simp [ρ, hn], ?_, ?_⟩
  · have hf : fderiv ℝ ρ z = 2 • innerSL ℝ z := by
      dsimp [ρ]
      rw [fderiv_sub_const, fderiv_norm_sq_apply]
    intro he
    have := DFunLike.congr_fun (hf.symm.trans he) z
    simp [hn] at this
    nlinarith
  · ext w
    simp only [mem_inter_iff, mem_univ, and_true, mem_setOf_eq, true_and,
      mem_ball, dist_zero_right, ρ]
    constructor <;> intro h <;> nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - R)]

/-- Transport the local defining functions, including regularity at level zero. -/
theorem hasC2Boundary_image {D : Set ℂ} (hD : HasC2Boundary D)
    (F : ℂ ≃ₜ ℂ) (hF : ContDiff ℝ 2 F) (hInv : ContDiff ℝ 2 F.symm) :
    HasC2Boundary (F '' D) := by
  intro z hz
  rw [← F.image_frontier] at hz
  obtain ⟨y, hy, rfl⟩ := hz
  obtain ⟨U, hU, hyU, ρ, hρ, hzero, hreg, hset⟩ := hD y hy
  let σ : ℂ → ℝ := ρ ∘ F.symm
  have hσ : ContDiffOn ℝ 2 σ (F.symm ⁻¹' U) :=
    hρ.comp hInv.contDiffOn (fun _ hx => hx)
  have hopen := hU.preimage F.symm.continuous
  have hmem : F y ∈ F.symm ⁻¹' U := by simpa only [mem_preimage, F.symm_apply_apply] using hyU
  refine ⟨F.symm ⁻¹' U, hopen, hmem, σ, hσ, by simpa [σ] using hzero, ?_, ?_⟩
  · intro he
    have hcomp : σ ∘ F = ρ := by ext w; simp [σ]
    apply hreg
    rw [← hcomp, fderiv_comp _ ((hσ.contDiffAt (hopen.mem_nhds hmem)).differentiableAt (by decide)) (hF.differentiable (by decide) y), he]
    rfl
  · ext w
    have he := Set.ext_iff.mp hset (F.symm w)
    simpa [F.image_eq_preimage_symm, σ] using he

/-- The subgraph admits arbitrarily close smooth strict minorants. -/
theorem exists_smooth_minorant {g : ℝ → ℝ} (hg : UniformContinuous g)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ h : ℝ → ℝ, ContDiff ℝ ∞ h ∧ ∀ x, g x - 3 * ε < h x ∧ h x < g x - ε := by
  obtain ⟨k, hk, hkg⟩ := hg.exists_contDiff_dist_le hε
  refine ⟨fun x => k x - 2 * ε, hk.sub contDiff_const, fun x => ?_⟩
  obtain ⟨hl, hu⟩ := abs_lt.mp (show |k x - g x| < ε by simpa [Real.dist_eq] using hkg x)
  constructor <;> linarith

/-- Every compact nonempty subset of the subgraph fits inside one bounded,
connected smooth open test region compactly contained in the subgraph. -/
theorem exists_inner_domain {g : ℝ → ℝ} (hg : UniformContinuous g)
    {K : Set ℂ} (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ below g) :
    ∃ U : Set ℂ, IsOpen U ∧ Bornology.IsBounded U ∧ IsConnected U ∧
      HasC2Boundary U ∧ K ⊆ U ∧ closure U ⊆ below g := by
  let gap (z : ℂ) := g z.re - z.im
  have hgap : Continuous gap := (hg.continuous.comp Complex.continuous_re).sub
    Complex.continuous_im
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hgap.continuousOn
  have hgap₀ : 0 < gap z₀ := sub_pos.mpr (hsub hz₀)
  obtain ⟨h, hsmooth, hnear⟩ :=
    exists_smooth_minorant hg (show 0 < gap z₀ / 4 by positivity)
  have hmargin (z : ℂ) (hz : z ∈ K) : 0 < h z.re - z.im := by
    have hm := isMinOn_iff.mp hmin z hz
    change gap z₀ ≤ g z.re - z.im at hm
    linarith [(hnear z.re).1]
  let rad (z : ℂ) := (z.re ^ 2 + (h z.re - z.im) ^ 2) / (2 * (h z.re - z.im))
  have hheight : Continuous (fun z : ℂ => h z.re - z.im) :=
    (hsmooth.continuous.comp Complex.continuous_re).sub Complex.continuous_im
  have hrad : ContinuousOn rad K := by
    dsimp [rad]
    apply ContinuousOn.div
    · exact ((Complex.continuous_re.pow 2).add (hheight.pow 2)).continuousOn
    · exact (continuous_const.mul hheight).continuousOn
    · intro z hz
      positivity [hmargin z hz]
  obtain ⟨z₁, hz₁, hmax⟩ := hK.exists_isMaxOn hne hrad
  let R := |rad z₁| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  let shift (x : ℝ) := h x - R
  have hshift : ContDiff ℝ 2 shift := (hsmooth.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).sub contDiff_const
  let F := verticalShear shift hshift.continuous
  have hvertical : ContDiff ℝ 2 (fun z : ℂ => (shift z.re : ℂ) * Complex.I) :=
    (Complex.ofRealCLM.contDiff.comp (hshift.comp Complex.reCLM.contDiff)).mul contDiff_const
  have hF : ContDiff ℝ 2 F := by
    change ContDiff ℝ 2 (fun z : ℂ => z + (shift z.re : ℂ) * Complex.I)
    exact contDiff_id.add hvertical
  have hInv : ContDiff ℝ 2 F.symm := by
    change ContDiff ℝ 2 (fun z : ℂ => z - (shift z.re : ℂ) * Complex.I)
    exact contDiff_id.sub hvertical
  let U := F '' ball 0 R
  refine ⟨U, F.isOpenMap _ isOpen_ball, ?_, (isConnected_ball hR).image F F.continuous.continuousOn,
    hasC2Boundary_image (hasC2Boundary_ball_zero hR) F hF hInv, ?_, ?_⟩
  · exact ((isCompact_closedBall (0 : ℂ) R).image F.continuous).isBounded.subset
      (image_mono ball_subset_closedBall)
  · intro z hz
    have hlt : rad z < R := lt_of_le_of_lt (isMaxOn_iff.mp hmax z hz) (by
      dsimp [R]; linarith [le_abs_self (rad z₁)])
    have hm := (div_lt_iff₀ (show 0 < 2 * (h z.re - z.im) from mul_pos two_pos (hmargin z hz))).mp hlt
    refine ⟨F.symm z, ?_, F.apply_symm_apply _⟩
    rw [mem_ball, dist_zero_right, ← sq_lt_sq₀ (norm_nonneg _) hR.le,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    change (z - (shift z.re : ℂ) * Complex.I).re * _ + _ * _ < _
    simp [F, verticalShear, shift]
    nlinarith
  · change closure (F '' ball (0 : ℂ) R) ⊆ _
    rw [← F.image_closure, closure_ball _ hR.ne']
    rintro z ⟨w, hw, rfl⟩
    have hi : w.im ≤ R := (le_abs_self w.im).trans
      (w.abs_im_le_norm.trans (by simpa [mem_closedBall] using hw))
    change (w + (shift w.re : ℂ) * Complex.I).im < g (w + (shift w.re : ℂ) * Complex.I).re
    simp [shift]
    linarith [(hnear w.re).2]

end Muskat.Proof
