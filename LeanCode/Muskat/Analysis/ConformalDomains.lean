module

public import Muskat.Analysis.RiemannMapping
public import Muskat.Analysis.Weak
public import Muskat.Analysis.PoissonDisk
public import Muskat.One.InnerDomains

@[expose] public section

/-! Compactly contained smooth subdomains with solvable harmonic Dirichlet problems. -/

noncomputable section

open Set Metric Filter InnerProductSpace Function
open scoped Topology ContDiff

namespace Muskat.Proof

theorem isSimplyConnected_below {g : ℝ → ℝ} (hg : Continuous g) :
    IsSimplyConnected (below g) := by
  let B := {z : ℂ | z.im < 0}
  have hB : Convex ℝ B := (convex_Iio (0 : ℝ)).linear_preimage Complex.imLm
  haveI := hB.contractibleSpace (show B.Nonempty from ⟨-Complex.I, by simp [B]⟩)
  have he : below g = verticalShear g hg '' B := by
    ext z
    rw [Homeomorph.image_eq_preimage_symm]
    change z.im < g z.re ↔ (z - (g z.re : ℂ) * Complex.I).im < 0
    simp
  rw [he, Homeomorph.isSimplyConnected_image, IsSimplyConnected]
  infer_instance

theorem conformal_boundary {S : Set ℂ} {F : ℂ → ℂ} {r : ℝ}
    (hS : IsOpen S) (hF : AnalyticOnNhd ℂ F S) (hd : ∀ z ∈ S, deriv F z ≠ 0)
    (hr : 0 < r) {U : Set ℂ} (hU : U = S ∩ F ⁻¹' ball 0 r)
    (hcl : closure U ⊆ S) (hfr : ∀ z ∈ frontier U, ‖F z‖ = r) : HasC2Boundary U := by
  intro z hz
  have hzS := hcl (frontier_subset_closure hz)
  let q : ℂ → ℝ := fun w => ‖w‖ ^ 2 - r ^ 2
  have hq : ContDiff ℝ 2 q := (contDiff_norm_sq ℝ).sub contDiff_const
  have hFR : ContDiffOn ℝ 2 F S := fun w hw =>
    ((hF w hw).restrictScalars (𝕜 := ℝ)).contDiffAt.contDiffWithinAt
  refine ⟨S, hS, hzS, q ∘ F, hq.contDiffOn.comp hFR (mapsTo_univ _ _),
    by simp [q, hfr z hz], ?_, ?_⟩
  · have hD := ((hF z hzS).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    have hqD : fderiv ℝ q (F z) = 2 • innerSL ℝ (F z) := by
      dsimp [q]
      rw [fderiv_sub_const, fderiv_norm_sq_apply]
    have H := hq.differentiable (by norm_num) (F z) |>.hasFDerivAt.comp z hD |>.fderiv
    intro he
    rw [he, hqD] at H
    have H' := DFunLike.congr_fun H (F z / deriv F z)
    simp [ContinuousLinearMap.toSpanSingleton_apply, div_mul_cancel₀ _ (hd z hzS),
      hfr z hz, hr.ne'] at H'
  · ext w
    change (w ∈ U ∧ w ∈ S) ↔ w ∈ S ∧ ‖F w‖ ^ 2 - r ^ 2 < 0
    rw [hU]
    simp only [mem_inter_iff, mem_preimage, mem_ball_zero_iff]
    constructor
    · rintro ⟨⟨hs, hn⟩, _⟩
      exact ⟨hs, by nlinarith [norm_nonneg (F w)]⟩
    · rintro ⟨hs, hn⟩
      exact ⟨⟨hs, by nlinarith [norm_nonneg (F w)]⟩, hs⟩

/-- A Riemann map supplies arbitrarily large relatively compact smooth subdisks. -/
theorem exists_conformal_inner_disk {S K : Set ℂ} (hS : IsOpen S)
    (hsc : IsSimplyConnected S) (hS' : S ≠ univ) (hK : IsCompact K)
    (hne : K.Nonempty) (hKS : K ⊆ S) :
    ∃ (U : Set ℂ) (F G : ℂ → ℂ) (r : ℝ), 0 < r ∧ IsOpen U ∧ IsConnected U ∧
      Bornology.IsBounded U ∧ HasC2Boundary U ∧ K ⊆ U ∧ closure U ⊆ S ∧
      AnalyticOnNhd ℂ F (closure U) ∧ MapsTo F U (ball 0 r) ∧
      MapsTo F (closure U) (closedBall 0 r) ∧ MapsTo F (frontier U) (sphere 0 r) ∧
      ContinuousOn G (closedBall 0 r) ∧ MapsTo G (sphere 0 r) (frontier U) ∧
      LeftInvOn G F (closure U) := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨F, hFd, hb, _, hdn⟩ := Complex.exists_bijOn_unitBall_deriv_ne_zero
    hS hsc hS' (hKS hp)
  have hF := hFd.analyticOnNhd hS
  let e := hb.toPartialEquiv F S (ball 0 1)
  let G : ℂ → ℂ := e.symm
  have hl (x : ℂ) (hx : x ∈ S) : G (F x) = x := e.left_inv hx
  have hg (x : ℂ) (hx : x ∈ ball 0 1) : G x ∈ S := e.map_target hx
  have hi (x : ℂ) (hx : x ∈ ball 0 1) : F (G x) = x := e.right_inv hx
  have hG : ContinuousOn G (ball 0 1) := by
    intro w hw
    have hz := hg w hw
    have H := (hF _ hz).hasStrictDerivAt.map_nhds_eq (hdn _ hz)
    rw [hi w hw] at H
    apply ContinuousAt.continuousWithinAt
    change Tendsto G (𝓝 w) (𝓝 (G w))
    rw [← H, tendsto_map'_iff]
    apply tendsto_id.congr'
    filter_upwards [hS.mem_nhds hz] with x hx using (hl x hx).symm
  obtain ⟨z, hz, hmax⟩ := hK.exists_isMaxOn ⟨p, hp⟩ ((hFd.continuousOn.mono hKS).norm)
  have hz1 := mem_ball_zero_iff.mp (hb.mapsTo (hKS hz))
  obtain ⟨r, hrz, hr1⟩ := exists_between hz1
  have hr : 0 < r := (norm_nonneg _).trans_lt hrz
  have hB : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  let U := S ∩ F ⁻¹' ball 0 r
  have hU : IsOpen U := hFd.continuousOn.isOpen_inter_preimage hS isOpen_ball
  have hKU : K ⊆ U := fun w hw => ⟨hKS hw, mem_ball_zero_iff.mpr ((hmax hw).trans_lt hrz)⟩
  have him : G '' ball 0 r = U := by
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hv1 := hB (ball_subset_closedBall hv)
      exact ⟨hg v hv1, by change F (G v) ∈ ball 0 r; rwa [hi v hv1]⟩
    · intro hw
      exact ⟨F w, hw.2, hl w hw.1⟩
  have hGc := hG.mono hB
  have hcompact := (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn hGc
  have hcl : closure U = G '' closedBall 0 r := by
    rw [← him]
    apply Subset.antisymm (closure_minimal (image_mono ball_subset_closedBall) hcompact.isClosed)
    rw [← closure_ball _ hr.ne']
    apply ContinuousOn.image_closure
    rwa [closure_ball _ hr.ne']
  have hclS : closure U ⊆ S := by
    rw [hcl]
    rintro _ ⟨v, hv, rfl⟩
    exact hg v (hB hv)
  have hci : MapsTo F (closure U) (closedBall 0 r) := by
    rw [hcl]
    rintro _ ⟨v, hv, rfl⟩
    rwa [hi v (hB hv)]
  have hsph : MapsTo F (frontier U) (sphere 0 r) := by
    intro x hx
    rw [hU.frontier_eq] at hx
    have hxS := hclS hx.1
    have hbnd := hci hx.1
    rw [mem_sphere, dist_zero_right]
    exact le_antisymm (mem_closedBall_zero_iff.mp hbnd) (le_of_not_gt fun h =>
      hx.2 ⟨hxS, mem_ball_zero_iff.mpr h⟩)
  have hGfr : MapsTo G (sphere 0 r) (frontier U) := by
    intro v hv
    have hvC := sphere_subset_closedBall hv
    rw [hU.frontier_eq]
    refine ⟨hcl ▸ mem_image_of_mem G hvC, ?_⟩
    intro hu
    have hlt : F (G v) ∈ ball 0 r := hu.2
    rw [hi v (hB hvC)] at hlt
    exact (mem_sphere.mp hv).not_lt (mem_ball.mp hlt)
  refine ⟨U, F, G, r, hr, hU, him ▸ (isConnected_ball hr).image G
    (hGc.mono ball_subset_closedBall), hcompact.isBounded.subset (hcl ▸ subset_closure),
    conformal_boundary hS hF hdn hr rfl hclS (fun x hx => by
      simpa only [mem_sphere, dist_zero_right] using hsph hx), hKU, hclS, hF.mono hclS,
    (fun _ hx => hx.2), hci, hsph, hGc, hGfr, fun x hx => hl x (hclS hx)⟩

/-- Every compact nonempty subset of a continuous subgraph lies inside a smooth test
domain where all continuous boundary data admit harmonic extensions. -/
theorem exists_inner_dirichlet_domain {g : ℝ → ℝ} (hg : Continuous g) {K : Set ℂ}
    (hK : IsCompact K) (hne : K.Nonempty) (hsub : K ⊆ below g) :
    ∃ U : Set ℂ, IsOpen U ∧ IsConnected U ∧ Bornology.IsBounded U ∧ HasC2Boundary U ∧
      K ⊆ U ∧ closure U ⊆ below g ∧
      ∀ k : ℂ → ℝ, ContinuousOn k (frontier U) →
        ∃ h : ℂ → ℝ, ContinuousOn h (closure U) ∧ HarmonicOnNhd h U ∧ EqOn h k (frontier U) := by
  have hproper : below g ≠ univ := by
    intro he
    have H : apex g 0 ∈ below g := he ▸ mem_univ _
    exact (lt_irrefl (g 0)) H
  obtain ⟨U, F, G, r, hr, hU, hn, hb, hC, hKU, hcl, hF, hF₁, hF₂, hF₃, hG, hG₁, hGF⟩ :=
    exists_conformal_inner_disk (isOpen_below hg) (isSimplyConnected_below hg) hproper hK hne hsub
  refine ⟨U, hU, hn, hb, hC, hKU, hcl, ?_⟩
  intro k hk
  obtain ⟨v, hvc, hvh, hvk⟩ := poissonDirichletDisk hr
    (hk.comp (hG.mono sphere_subset_closedBall) hG₁)
  obtain ⟨H, hHa, hHe⟩ := hvh.exists_analyticOnNhd_ball_re_eq
  refine ⟨v ∘ F, hvc.comp hF.continuousOn hF₂, ?_, ?_⟩
  · intro x hx
    have ha := (hHa (F x) (hF₁ hx)).comp (hF x (subset_closure hx))
    apply (harmonicAt_congr_nhds (f₂ := fun z => (H (F z)).re) ?_).mpr ha.harmonicAt_re
    filter_upwards [hU.mem_nhds hx] with y hy using (hHe (hF₁ hy)).symm
  · intro x hx
    exact (hvk (hF₃ hx)).trans (congrArg k (hGF (frontier_subset_closure hx)))

end Muskat.Proof
