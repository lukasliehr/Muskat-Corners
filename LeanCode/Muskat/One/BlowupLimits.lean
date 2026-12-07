module

public import Muskat.One.UniqueBlowup

@[expose] public section

/-! # The unique tangent profile and the sublinear gradient of a flat blow-down -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem loc_reparam {X Y ι κ : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]
    {f : ι → X → Y} {g : X → Y} {l : Filter ι} {p : Filter κ}
    (h : TendstoLocallyUniformly f g l) {v : κ → ι} (hv : Tendsto v p l) :
    TendstoLocallyUniformly (f ∘ v) g p := by
  apply Metric.tendstoLocallyUniformly_iff.mpr
  intro ε hε x
  obtain ⟨O,hO,H⟩ := Metric.tendstoLocallyUniformly_iff.mp h ε hε x
  exact ⟨O,hO,hv H⟩

theorem loc_scalePos {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y] {f : ℝ → X → Y} {g : X → Y}
    {p : Filter ℝ} (hp : ∀ᶠ r in p, 0 < r) (v : ℝ → ℝ) (hv : Tendsto v p atTop) {e : ℝ}
    (he : ∀ r > 0, Real.exp (e*v r) = r)
    (h : TendstoLocallyUniformly (fun t => f (Real.exp (e*t))) g atTop) : TendstoLocallyUniformly f g p := by
  apply (loc_reparam h hv).congr_inseparable
  filter_upwards [hp] with r hr
  intro x
  apply Inseparable.of_eq
  simp [Function.comp_def,he r hr]

/-- The actual unique contact blow-up for a supplied flow, with the tangent cone
from the two original derivatives. -/
theorem unique_contact_blowup (S : Muskat.OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0))
    {t x s m : ℝ} (ht : 0 < t) (hpin : S.f t x = S.f 0 x) (hside : InitialSides (S.f 0) x s m) :
    let c := apex (S.f 0) x
    ∃ Q : GraphObstacle L, Q.initial = tangentGraph s m ∧ Q.current 0 = 0 ∧ HomogeneousQuadratic Q.u ∧
      TendstoLocallyUniformly (fun r => rescaleGraph (S.f t) c r) Q.current (𝓝[>] 0) ∧
      TendstoLocallyUniformly (fun r => rescaleField (witness S t) c r) Q.u (𝓝[>] 0) ∧
      TendstoLocallyUniformly (fun r => fderiv ℝ (rescaleField (witness S t) c r)) (fderiv ℝ Q.u) (𝓝[>] 0) := by
  intro c
  let P := (OneFluid.profile S hL ht).rescale c zero_lt_one
  have h0 : P.current 0 = 0 := by simp [P,GraphObstacle.rescale,OneFluid.profile,rescaleGraph,c,apex,hpin]
  have ig (r : ℝ) : rescaleGraph P.initial 0 r = rescaleGraph (S.f 0) c r := by
    funext y; simp [P,GraphObstacle.rescale,OneFluid.profile,rescaleGraph]
  have cg (r : ℝ) : rescaleGraph P.current 0 r = rescaleGraph (S.f t) c r := by
    funext y; simp [P,GraphObstacle.rescale,OneFluid.profile,rescaleGraph]
  have ug (r : ℝ) : rescaleField P.u 0 r = rescaleField (witness S t) c r := by
    funext z; simp [P,GraphObstacle.rescale,OneFluid.profile,rescaleField,scalePoint]
  have hinit := initial_tangent_limit hL.continuous hside (fun τ : ℝ => Real.exp_pos (-1*τ))
    (show Tendsto (fun τ : ℝ => Real.exp (-1*τ)) atTop (𝓝 0) by simpa only [neg_one_mul,Function.comp_def] using Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  obtain ⟨Q,hI,hC,hom,hg,hu,hd⟩ := unique_log_blowup P h0 (e := -1) (by norm_num) (s := s) (t := m)
    (fun z => by simpa only [logProfile,GraphObstacle.rescale,ig,c] using (tendstoLocallyUniformlyOn_univ.mpr hinit).tendsto_at (mem_univ z))
  refine ⟨Q,hI,hC,hom,?_,?_,?_⟩
  all_goals
    apply loc_scalePos (p := 𝓝[>] 0) self_mem_nhdsWithin (fun r => -Real.log r)
      (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero) (e := -1) (fun r hr => by simp [Real.exp_log hr])
    first | simpa only [logProfile,GraphObstacle.rescale,cg] using hg
          | simpa only [logProfile,GraphObstacle.rescale,ug] using hu
          | simpa only [logProfile,GraphObstacle.rescale,ug] using hd

/-- The blow-down of the field and its first derivatives is zero for a global
profile having an affine initial graph and a free point over the origin. -/
theorem flat_blowdown {L : ℝ≥0} (P : GraphObstacle L) (hp : P.current 0 = 0)
    {s a : ℝ} (hi : P.initial = fun x => a+s*x) :
    TendstoLocallyUniformly (fun r => rescaleField P.u 0 r) 0 atTop ∧
    TendstoLocallyUniformly (fun r => fderiv ℝ (rescaleField P.u 0 r)) 0 atTop := by
  have hinit (x : ℝ) : Tendsto (fun τ => (logProfile P 1 τ).initial x) atTop (𝓝 (tangentGraph s s x)) := by
    have H := (tendsto_inv_atTop_zero.comp Real.tendsto_exp_atTop).const_mul a
    have he (τ : ℝ) : (logProfile P 1 τ).initial x = a*(Real.exp τ)⁻¹+s*x := by
      simp [logProfile,GraphObstacle.rescale,rescaleGraph,hi]; field_simp
    simp only [he,tangentGraph,ite_self]
    simpa using H.add_const (s*x)
  obtain ⟨Q,hQ,h0,hH,_,hu,hd⟩ := unique_log_blowup P hp (e := 1) (by norm_num) hinit
  have hz : Q.u = 0 := flat_homogeneous_zero Q hH (s := s) (by rw [hQ]; funext z; simp [tangentGraph]) h0
  rw [hz] at hu hd
  rw [show fderiv ℝ (0 : ℂ → ℝ) = 0 from fderiv_const (𝕜 := ℝ) (E := ℂ) (0:ℝ)] at hd
  constructor
  all_goals
    apply loc_scalePos (p := atTop) (eventually_gt_atTop 0) Real.log Real.tendsto_log_atTop (e := 1) (fun r hr => by simp [Real.exp_log hr])
    first | exact hu | simpa only [Pi.zero_def,fderiv_const,logProfile,GraphObstacle.rescale] using hd

/-- Quantitative little-o statement on growing disks for flat-initial profiles. -/
theorem flat_gradient_sublinear {L : ℝ≥0} (P : GraphObstacle L) (hp : P.current 0 = 0)
    {s a : ℝ} (hi : P.initial = fun x => a+s*x) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, ∀ z ∈ closedBall (0:ℂ) R, ‖fderiv ℝ P.u z‖ ≤ ε*R := by
  have hg := (flat_blowdown P hp hi).2
  have h := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp hg _ (isCompact_closedBall (0:ℂ) 1)) ε hε
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with R hR hr z hz
  let w := R⁻¹ • z
  have hw : w ∈ closedBall (0:ℂ) 1 := by
    rw [mem_closedBall_zero_iff,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_le_one hr]
    exact mem_closedBall_zero_iff.mp hz
  have he : fderiv ℝ (rescaleField P.u 0 R) w = R⁻¹ • fderiv ℝ P.u z := by
    apply ContinuousLinearMap.ext
    intro v
    change spatialD v (rescaleField P.u 0 R) w = R⁻¹ * fderiv ℝ P.u z v
    rw [spatialD_rescaleField (P.smooth.differentiable (by decide)) _ hr]
    simp only [scalePoint,w,zero_add,smul_inv_smul₀ hr.ne',spatialD,div_eq_inv_mul]
  have H := hR w hw
  change dist 0 (fderiv ℝ (rescaleField P.u 0 R) w) < ε at H
  rw [he,dist_zero_left,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_lt_iff₀ hr] at H
  exact H.le

end Muskat.Proof
