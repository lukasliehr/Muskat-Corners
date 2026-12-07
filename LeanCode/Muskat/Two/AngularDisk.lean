module

public import Muskat.Two.ConformalPhase
public import Muskat.Two.AngularSpectrum
public import Muskat.Two.AngularCoordinate

@[expose] public section

/-! # Local radial projection on disks meeting the cone vertex

The projection law needs no hypothesis at large radius. Continuity at the
vertex bounds the conjugate pair and eliminates the singular radial power.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval
open scoped Topology Interval

local instance (a b : ℝ) : CompactSpace (Set.uIcc a b) := isCompact_iff_compactSpace.mp isCompact_uIcc

namespace Muskat.Two.AngularRadial

theorem disk_conserved {f : ℂ → ℂ} (hf : Continuous f) {m n k a b c T : ℝ}
    (hm : m ≠ 0) (hn : n ≠ 0) (hab : a ≤ b) (hbc : b ≤ c)
    (hD : DifferentiableOn ℂ (fun z => stretch m⁻¹ (f z)) {z | z.re<T ∧ z.im ∈ Ioo a b})
    (hE : DifferentiableOn ℂ (fun z => stretch n⁻¹ (f z)) {z | z.re<T ∧ z.im ∈ Ioo b c})
    (A B : ℂ) (hb : arc m k A b = arc n k B b) (hc : arc m k A a = arc n k B c)
    (per : ∀ t, f (logPoint t a)=f (logPoint t c)) {s t : ℝ} (hs : s<T) (ht : t<T) :
    Real.exp (-k*t)*(projection f m k A a b t + projection f n k B b c t) =
      Real.exp (-k*s)*(projection f m k A a b s + projection f n k B b c s) := by
  have H := rectangle_local hf hm hab A s t (k:=k) (hD.mono (fun _ hz => ⟨hz.1.2.trans (max_lt hs ht),hz.2⟩))
  have G := rectangle_local hf hn hbc B s t (k:=k) (hE.mono (fun _ hz => ⟨hz.1.2.trans (max_lt hs ht),hz.2⟩))
  have hper : horizontal f k s t a (arc m k A a)=horizontal f k s t c (arc n k B c) := by
    apply intervalIntegral.integral_congr;intro t _;dsimp only;rw [hc,per]
  rw [hb,hper] at H;linarith

theorem arc_bounded {f : ℂ → ℂ} {B t : ℝ} (hB : ∀ θ, ‖f (logPoint t θ)‖ ≤ B)
    (m k : ℝ) (A : ℂ) (a b : ℝ) :
    |projection f m k A a b t| ≤ (|m|+|m⁻¹|)*B*‖(⟨arc m k A,arc_continuous m k A⟩ : C(ℝ,ℂ)).comp
      (⟨Subtype.val,continuous_subtype_val⟩ : C(Set.uIcc a b,ℝ))‖*|b-a| := by
  let V : C(Set.uIcc a b,ℂ) := ⟨fun x => arc m k A x,(arc_continuous m k A).comp continuous_subtype_val⟩
  apply intervalIntegral.norm_integral_le_of_norm_le_const (a:=a) (b:=b) (f:=fun θ => pair m (f (logPoint t θ)) (arc m k A θ))
  intro θ hθ
  exact (pair_bound ..).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hB θ) (by positivity))
    (V.norm_coe_le_norm ⟨θ,uIoc_subset_uIcc hθ⟩) (norm_nonneg _) (mul_nonneg (by positivity) ((norm_nonneg _).trans (hB θ))))

end Muskat.Two.AngularRadial

namespace Muskat.Two.AngularCone
open AngularRadial
variable (C : AngularCone)

/-- The weighted angular component of the stream on a physical circle. -/
def diskCoefficient {k : ℝ} (Q : C.Transfer k) (F : ℂ → ℂ) (r : ℝ) : ℝ :=
  ∫ x : I, (F (r • unitPhase (C.theta x))).re*(C.streamFactor Q x) ∂C.streamMeasure

/-- Each positive stream projection on a disk has exactly the regular power
law, including when the transmission solution is specified only in that disk. -/
theorem radial_mode_on_disk {k R : ℝ} (Q : C.Transfer k) (hk : 0 < k) {F : ℂ → ℂ} (cF : Continuous F)
    (hL : AnalyticOnNhd ℂ (fun z => stretch C.lower⁻¹ (F z)) (sector (-C.lowerAngle) C.lowerAngle ∩ ball 0 R))
    (hU : AnalyticOnNhd ℂ (fun z => stretch C.upper⁻¹ (F z)) (sector C.lowerAngle (2*π-C.lowerAngle) ∩ ball 0 R))
    {r r₀ : ℝ} (hr : 0 < r) (hrR : r < R) (h₀ : 0 < r₀) (h₀R : r₀ < R) :
    C.diskCoefficient Q F r = (r/r₀)^k*C.diskCoefficient Q F r₀ := by
  let f (z : ℂ) := F (Complex.exp z)
  have cf : Continuous f := cF.comp Complex.continuous_exp
  let a := -C.lowerAngle
  let b := C.lowerAngle
  let c := 2*π-C.lowerAngle
  have ab : a≤b := by dsimp [a,b];linarith [C.angle_pos]
  have bc : b≤c := by dsimp [b,c];linarith [C.angle_lt,Real.pi_pos]
  have hR := hr.trans hrR
  have analytic (l h m : ℝ) (H : AnalyticOnNhd ℂ (fun z => stretch m⁻¹ (F z)) (sector l h ∩ ball 0 R)) :
      DifferentiableOn ℂ (fun z => stretch m⁻¹ (f z)) {z | z.re<Real.log R ∧ z.im ∈ Ioo l h} := by
    intro z hz
    have H' := H (Complex.exp z) ⟨⟨z,hz.2,rfl⟩,mem_ball_zero_iff.mpr (by rw [Complex.norm_exp,← Real.exp_log hR];exact Real.exp_lt_exp.mpr hz.1)⟩
    exact (H'.differentiableAt.comp z Complex.differentiableAt_exp).differentiableWithinAt
  have per (t : ℝ) : f (logPoint t a)=f (logPoint t c) := by
    simp only [f,exp_logPoint]
    rw [show c=a+2*π by dsimp [c,a];ring,unitPhase_period]
  let M (d : ℝ) (A B : ℂ) (t : ℝ) := projection f C.lower d A a b t+projection f C.upper d B b c t
  have law (d : ℝ) (A B : ℂ) (hb : arc C.lower d A b=arc C.upper d B b)
      (hc : arc C.lower d A a=arc C.upper d B c) {s t : ℝ} (hs : s<Real.log R) (ht : t<Real.log R) :
      Real.exp (-d*t)*M d A B t=Real.exp (-d*s)*M d A B s :=
    disk_conserved cf C.lower_pos.ne' C.upper_pos.ne' ab bc (analytic _ _ _ hL) (analytic _ _ _ hU) A B hb hc per hs ht
  have reg (t : ℝ) (ht : t < Real.log R) : M (-k) (starRingEnd ℂ Q.left) (starRingEnd ℂ Q.right) t=0 := by
    let N := M (-k) (starRingEnd ℂ Q.left) (starRingEnd ℂ Q.right)
    have H : ∀ᶠ s in atBot, Real.exp (k*s)*N s = Real.exp (k*t)*N t := by
      filter_upwards [eventually_lt_atBot (Real.log R)] with s hs
      simpa only [neg_neg,N] using law (-k) _ _ (by simpa only [arc_reverse] using congrArg (starRingEnd ℂ) Q.seam)
        (by simpa only [arc_reverse] using congrArg (starRingEnd ℂ) Q.periodic) ht hs
    obtain ⟨B,hB⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn cF.continuousOn
    have bound : ∃ K : ℝ, ∀ᶠ s in atBot, |N s| ≤ K := by
      let V (m : ℝ) (A : ℂ) (a b : ℝ) : C(Set.uIcc a b,ℂ) :=
        ⟨fun θ => arc m (-k) A θ,(arc_continuous m (-k) A).comp continuous_subtype_val⟩
      let w (m : ℝ) (A : ℂ) (a b : ℝ) := (|m|+|m⁻¹|)*B*‖V m A a b‖*|b-a|
      refine ⟨w C.lower (starRingEnd ℂ Q.left) a b + w C.upper (starRingEnd ℂ Q.right) b c,?_⟩
      filter_upwards [eventually_le_atBot (0:ℝ)] with s hs
      have hh (θ : ℝ) : ‖f (logPoint s θ)‖ ≤ B := hB _ (mem_closedBall_zero_iff.mpr (by simp [Complex.norm_exp,hs]))
      exact (abs_add_le ..).trans (add_le_add (arc_bounded hh ..) (arc_bounded hh ..))
    obtain ⟨K,hK⟩ := bound
    have HE := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hk).mpr tendsto_id)
    have hz : Tendsto (fun s => Real.exp (k*s)*N s) atBot (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      apply squeeze_zero' (.of_forall fun _ => norm_nonneg _) _ (show Tendsto (fun s => Real.exp (k*s)*K) atBot (𝓝 0) by simpa using HE.mul_const K)
      filter_upwards [hK] with s hs
      simpa only [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)] using mul_le_mul_of_nonneg_left hs (Real.exp_pos (k*s)).le
    have hh := tendsto_nhds_unique_of_eventuallyEq hz tendsto_const_nhds H
    exact (mul_eq_zero.mp hh.symm).resolve_left (Real.exp_ne_zero _)
  have rep (t : ℝ) (ht : t<Real.log R) : M k Q.left Q.right t = 2*C.diskCoefficient Q F (Real.exp t) := by
    have H := reg t ht
    have hs := C.stream_inner cf t k (a:=C.streamFactor Q)
      (fun x hx => congrArg Complex.re (Q.value_left (C.theta_le_split.mpr hx)))
      (fun x hx => congrArg Complex.re (Q.value_right (by
        rcases hx.eq_or_lt with rfl|hx
        · rw [C.theta_split]
        · exact le_of_not_ge (fun hn => hx.not_ge (C.theta_le_split.mp hn)))))
    change (∫ x : I, (F (Complex.exp (logPoint t (C.theta x)))).re*C.streamFactor Q x ∂C.streamMeasure) = _ at hs
    simp only [exp_logPoint] at hs
    change C.diskCoefficient Q F (Real.exp t) = _ at hs
    simp only [M,projection_components cf,streamArc_reverse,conjugateArc_reverse] at H ⊢
    rw [hs];dsimp only [a,b,c] at *;linarith
  have h₁ := Real.log_lt_log hr hrR
  have h₂ := Real.log_lt_log h₀ h₀R
  have H := law k Q.left Q.right Q.seam Q.periodic h₂ h₁
  rw [rep _ h₁,rep _ h₂,Real.exp_log hr,Real.exp_log h₀] at H
  have H' := congrArg (fun x : ℝ => Real.exp (k*Real.log r)*x) H
  change _*(_*_) = _*(_*_) at H'
  rw [← mul_assoc,← Real.exp_add,show k*Real.log r+-k*Real.log r=0 by ring,Real.exp_zero,one_mul,
    ← mul_assoc,← Real.exp_add] at H'
  rw [Real.rpow_def_of_pos (div_pos hr h₀),Real.log_div hr.ne' h₀.ne',show (Real.log r-Real.log r₀)*k = k*Real.log r+-k*Real.log r₀ by ring]
  linarith

/-- Local separation directly from the scalar weak transmission equation. The
elliptic coefficient can be arbitrary outside the disk. Its continuous
conjugate is constructed from the weak gradient of the scalar solution. -/
theorem radial_mode_of_transmission {k R : ℝ} (Q : C.Transfer k) (hk : 0 < k)
    {u : ℂ → ℝ} {D : ℂ → ℂ} {m : ℂ → ℝ} (cu : Continuous u) (hu : WeakSpatialGradient u D)
    (hD : ConductiveGradient m D) (hm : Measurable m) {l M : ℝ} (hl : 0 < l)
    (hbound : ∀ z, l ≤ m z ∧ m z ≤ M)
    (hL : ∀ z ∈ sector (-C.lowerAngle) C.lowerAngle ∩ ball 0 R, m z = C.lower)
    (hU : ∀ z ∈ sector C.lowerAngle (2*π-C.lowerAngle) ∩ ball 0 R, m z = C.upper)
    {r r₀ : ℝ} (hr : 0 < r) (hrR : r < R) (h₀ : 0 < r₀) (h₀R : r₀ < R) :
    (∫ x : I, u (r • unitPhase (C.theta x))*C.streamFactor Q x ∂C.streamMeasure) =
      (r/r₀)^k*(∫ x : I, u (r₀ • unitPhase (C.theta x))*C.streamFactor Q x ∂C.streamMeasure) := by
  obtain ⟨v,cv,hv,_⟩ := conjugate_exists hu hD hm hl hbound
  let F (z : ℂ) : ℂ := ⟨u z,v z⟩
  have cF : Continuous F := Complex.equivRealProdCLM.symm.continuous.comp (cu.prodMk cv)
  have hopen (a b : ℝ) : IsOpen (sector a b ∩ ball 0 R) :=
    (Complex.isOpenMap_exp _ (isOpen_Ioo.preimage Complex.continuous_im)).inter isOpen_ball
  have A (a b n : ℝ) (hn : n ≠ 0) (h : ∀ z ∈ sector a b ∩ ball 0 R,m z=n) :
      AnalyticOnNhd ℂ (fun z => stretch n⁻¹ (F z)) (sector a b ∩ ball 0 R) := by
    simpa [stretch,F,div_eq_mul_inv,mul_comm n⁻¹] using analytic_constant_phase cu cv hu hv (hopen a b) hn h
  exact C.radial_mode_on_disk Q hk cF (A _ _ _ C.lower_pos.ne' hL) (A _ _ _ C.upper_pos.ne' hU) hr hrR h₀ h₀R

end Muskat.Two.AngularCone
