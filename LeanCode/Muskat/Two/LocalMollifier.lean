module

public import Muskat.Two.LocalEnergy
public import Muskat.Two.VelocityResidual

@[expose] public section

/-! Local square-integrable approximation by compact, smooth spatial
convolution, including convergence of the two gradients of a weak primitive. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric InnerProductSpace Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff Convolution

namespace Muskat.Two

theorem toLp2_norm_sq {f : ℂ → ℝ} {μ : Measure ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖^2 = ∫ y, f y^2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with y hy
  rw [hy,real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]

theorem translation_square_tendsto {f : ℂ → ℝ} (hf : MemLp f 2 volume) :
    Tendsto (fun u : ℂ => ∫ y, (f (y-u)-f y)^2) (𝓝 0) (𝓝 0) := by
  let V := hf.toLp f
  let shift (u : ℂ) : C(ℂ,ℂ) := ⟨fun y => y-u,continuous_id.sub continuous_const⟩
  have hm (u : ℂ) : MeasurePreserving (shift u) volume volume :=
    show MeasurePreserving (fun y : ℂ => y+(-u)) volume volume from measurePreserving_add_right volume _
  let T (u : ℂ) : Lp ℝ 2 (volume : Measure ℂ) := Lp.compMeasurePreserving (shift u) (hm u) V
  have hc : Continuous T := (continuous_const (y := V)).compMeasurePreservingLp
    (ContinuousMap.continuous_of_continuous_uncurry shift (continuous_snd.sub continuous_fst)) hm (by norm_num)
  have he (u) : ‖T u-V‖^2 = ∫ y, (f (y-u)-f y)^2 := by
    have hu := hf.comp_measurePreserving (hm u)
    have h := toLp2_norm_sq (hu.sub hf)
    have heq : T u - V = (hu.sub hf).toLp _ := by
      change Lp.compMeasurePreserving (shift u) (hm u) (hf.toLp _) - hf.toLp f = _
      rw [Lp.toLp_compMeasurePreserving]
      rfl
    simpa only [heq,Pi.sub_apply,Function.comp_apply,shift,ContinuousMap.coe_mk] using h
  have h0 : T 0 = V := by
    apply Lp.ext
    have hh := Lp.coeFn_compMeasurePreserving V (hm 0)
    simpa only [T,shift,ContinuousMap.coe_mk,sub_zero,Function.comp_def] using hh
  have h := ((hc.sub (continuous_const (y := V))).norm.pow 2).tendsto (0:ℂ)
  change Tendsto (fun u => ‖T u-V‖^2) _ (𝓝 (‖T 0-V‖^2)) at h
  rw [h0,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  simpa only [he] using h

/-- Smooth unit-mass bumps at an explicit sequence of scales. -/
def smoothingBump (n : ℕ) : ContDiffBump (0:ℂ) :=
  ⟨1/(2*(n+1:ℝ)),1/(n+1:ℝ),by positivity,by apply one_div_lt_one_div_of_lt (by positivity); linarith [Nat.cast_nonneg (α := ℝ) n]⟩

def smoothed (f : ℂ → ℝ) (n : ℕ) (x : ℂ) : ℝ :=
  ∫ y, (smoothingBump n).normed volume y * f (x-y)

theorem smoothed_smooth {f : ℂ → ℝ} (hf : LocallyIntegrable f) (n : ℕ) : ContDiff ℝ ∞ (smoothed f n) :=
  (smoothingBump n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.mul ℝ ℝ)
    (smoothingBump n).contDiff_normed hf

theorem weighted_square {b u : ℂ → ℝ} (hb : ∀ x, 0 ≤ b x) (hb₁ : ∫ x, b x = 1)
    (hi : Integrable (fun x => b x*u x)) (hEi : Integrable (fun x => b x*u x^2)) :
    (∫ x, b x*u x)^2 ≤ ∫ x, b x*u x^2 := by
  have hbi := integrable_of_integral_eq_one hb₁
  let m := ∫ x, b x*u x
  have hh : 0 ≤ ∫ x, b x*(u x-m)^2 := integral_nonneg fun x => mul_nonneg (hb x) (sq_nonneg _)
  have he (x : ℂ) : b x*(u x-m)^2 = b x*u x^2 - (2*m)*(b x*u x) + b x*m^2 := by ring
  have h_add := integral_add (hEi.sub (hi.const_mul (2*m))) (hbi.mul_const (m^2))
  simp only [Pi.sub_apply] at h_add
  simp only [he,h_add,integral_sub hEi (hi.const_mul (2*m)),integral_const_mul,integral_mul_const,hb₁,one_mul] at hh
  change 0 ≤ (∫ x, b x*u x^2) - (2*m)*m +m^2 at hh
  change m^2 ≤ _
  linarith

theorem mollifier_global_square {f : ℂ → ℝ} (hf : MemLp f 2 volume) (hfm : Measurable f) :
    Tendsto (fun n => ∫ x, (smoothed f n x-f x)^2) atTop (𝓝 0) := by
  let D (t x : ℂ) := f (x-t)-f x
  let E (t : ℂ) := ∫ x, (D t x)^2
  have hD (t) : MemLp (D t) 2 volume :=
    ((hf.comp_measurePreserving (measurePreserving_add_right volume (-t))).sub hf)
  have e0 (t : ℂ) : 0 ≤ E t := integral_nonneg fun _ => sq_nonneg _
  have small := translation_square_tendsto hf
  have hfL : LocallyIntegrable f := hf.locallyIntegrable (by norm_num)
  apply NormedAddGroup.tendsto_nhds_zero.mpr
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.mem_nhds_iff.mp
    (small.eventually_lt_const (show 0 < ε/2 by linarith))
  have hr : Tendsto (fun n : ℕ => 1/(n+1:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  filter_upwards [hr.eventually_lt_const hδ] with n hn
  let b := (smoothingBump n).normed volume
  have hb : ∫ x, b x = 1 := (smoothingBump n).integral_normed
  have hbpos (x : ℂ) : 0 ≤ b x := (smoothingBump n).nonneg_normed x
  have hbc : Continuous b := (smoothingBump n).continuous_normed
  have hbi : Integrable b := (smoothingBump n).integrable_normed
  have hbC : HasCompactSupport b := (smoothingBump n).hasCompactSupport_normed
  have hs (t) (ht : b t ≠ 0) : E t < ε/2 := by
    have hmem : t ∈ Function.support b := ht
    rw [show Function.support b = ball 0 (1/(n+1:ℝ)) from (smoothingBump n).support_normed_eq] at hmem
    exact hd ((ball_subset_ball hn.le) hmem)
  let F (p : ℂ × ℂ) := b p.1*(D p.1 p.2)^2
  have hFm : Measurable F := (hbc.measurable.comp measurable_fst).mul
    (((hfm.comp (measurable_snd.sub measurable_fst)).sub (hfm.comp measurable_snd)).pow_const 2)
  have row (t : ℂ) : Integrable (fun x => F (t,x)) := (hD t).integrable_sq.const_mul (b t)
  have hrow (t : ℂ) : (∫ x, ‖F (t,x)‖) = b t * E t := by
    simp only [F,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hbpos _) (sq_nonneg _)),E,integral_const_mul]
  have hiF : Integrable F (volume.prod volume) := by
    apply (integrable_prod_iff hFm.aestronglyMeasurable).mpr
    refine ⟨.of_forall row,?_⟩
    apply (hbi.mul_const (ε/2)).mono' hFm.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards with t
    rw [hrow,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hbpos _) (e0 _))]
    by_cases h : b t = 0
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hs t h).le (hbpos t)
  have hest : ∀ᵐ x : ℂ, (smoothed f n x-f x)^2 ≤ ∫ t, F (t,x) := by
    filter_upwards [hiF.prod_left_ae] with x hx
    have hm : Integrable (fun t => b t*f (x-t)) := hbC.convolutionExists_left (ContinuousLinearMap.mul ℝ ℝ) hbc hfL x
    have hh (t) : b t*D t x = b t*f (x-t)-b t*f x := by dsimp [D]; ring
    have hi : Integrable (fun t => b t*D t x) := by simp_rw [hh]; exact hm.sub (hbi.mul_const _)
    have ht := weighted_square hbpos hb hi hx
    simpa only [hh,integral_sub hm (hbi.mul_const _),integral_mul_const,hb,one_mul,smoothed,b,F] using ht
  have hsq : Integrable (fun x => (smoothed f n x-f x)^2) := by
    apply hiF.integral_prod_right.mono' (((smoothed_smooth hfL n).continuous.measurable.sub hfm).pow_const 2).aestronglyMeasurable
    filter_upwards [hest] with x hx
    change ‖(smoothed f n x-f x)^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hx
  have bound := integral_mono_ae hsq hiF.integral_prod_right hest
  rw [← integral_prod_symm F hiF,integral_prod F hiF] at bound
  have hh (t : ℂ) : (∫ x, F (t,x)) = b t*E t := by simp only [F,E,integral_const_mul]
  simp_rw [hh] at bound
  have ee : ∀ᵐ t : ℂ, b t*E t ≤ b t*(ε/2) := by
    filter_upwards with t
    by_cases ht : b t = 0
    · simp [ht]
    · exact mul_le_mul_of_nonneg_left (hs t ht).le (hbpos t)
  have hInt := hiF.integral_prod_left
  simp_rw [hh] at hInt
  have hlast := integral_mono_ae hInt (hbi.mul_const _) ee
  rw [integral_mul_const,hb,one_mul] at hlast
  rw [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  exact (bound.trans hlast).trans_lt (by linarith)

/-- A representative which is locally square integrable also has a globally
strongly measurable representative and can be convolved on every bounded set. -/
theorem locallyIntegrable_of_compact_memLp {u : ℂ → ℝ} (hu : ∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K)) :
    LocallyIntegrable u := by
  rw [locallyIntegrable_iff]
  intro K hK
  letI : IsFiniteMeasure (volume.restrict K) := isFiniteMeasure_restrict.mpr hK.measure_lt_top.ne
  exact (hu K hK).integrable (by norm_num)

theorem smoothed_ae_congr {f g : ℂ → ℝ} (h : f =ᵐ[volume] g) (n : ℕ) :
    smoothed f n = smoothed g n := by
  funext x
  apply integral_congr_ae
  filter_upwards [(volume.measurePreserving_sub_left x).quasiMeasurePreserving.ae_eq_comp h] with y hy
  exact congrArg ((smoothingBump n).normed volume y * ·) hy

/-- Smooth spatial mollifiers converge in L² on every compact set, for an
arbitrary locally square integrable representative. -/
theorem mollifier_local_square {u : ℂ → ℝ} (hu : ∀ K : Set ℂ, IsCompact K → MemLp u 2 (volume.restrict K))
    {S : Set ℂ} (hS : IsCompact S) :
    Tendsto (fun n => ∫ x in S, (smoothed u n x-u x)^2) atTop (𝓝 0) := by
  obtain ⟨R,hR,hB⟩ := hS.isBounded.exists_pos_norm_lt
  let K := closedBall (0:ℂ) (R+1)
  have hcK : IsCompact K := isCompact_closedBall _ _
  let f := K.indicator u
  have hf : MemLp f 2 volume := (memLp_indicator_iff_restrict hcK.measurableSet.nullMeasurableSet).mpr (hu _ hcK)
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[volume] g := hf.aestronglyMeasurable.ae_eq_mk
  have hg := hf.ae_eq hfg
  have hm := mollifier_global_square hg hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hSf : HasCompactSupport f := hcK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (show Function.support f ⊆ K from support_indicator_subset) hcK.isClosed)
  have hSg (n : ℕ) : HasCompactSupport (smoothed g n) := by
    rw [← smoothed_ae_congr hfg]
    exact (smoothingBump n).hasCompactSupport_normed.convolution (ContinuousLinearMap.mul ℝ ℝ) hSf
  have hEi (n : ℕ) : Integrable (fun x => (smoothed g n x-g x)^2) := by
    have hs : MemLp (smoothed g n) 2 volume :=
      (smoothed_smooth (hg.locallyIntegrable (by norm_num)) n).continuous.memLp_of_hasCompactSupport (hSg n)
    exact (hs.sub hg).integrable_sq
  have hpt (n : ℕ) {x : ℂ} (hx : x ∈ S) : smoothed u n x = smoothed g n x := by
    rw [← smoothed_ae_congr hfg]
    apply integral_congr_ae
    apply Eventually.of_forall
    intro y
    by_cases h : (smoothingBump n).normed volume y = 0
    · simp [h]
    · have hnorm : y ∈ Function.support ((smoothingBump n).normed volume) := h
      rw [(smoothingBump n).support_normed_eq] at hnorm
      change y ∈ ball (0:ℂ) (1/(n+1:ℝ)) at hnorm
      have hy : ‖y‖ ≤ 1 := (mem_ball_zero_iff.mp hnorm).le.trans
        (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity))
      have hh : x-y ∈ K := mem_closedBall_zero_iff.mpr ((norm_sub_le ..).trans (add_le_add (hB x hx).le hy))
      exact congrArg ((smoothingBump n).normed volume y * ·) (indicator_of_mem hh u).symm
  have hmem {x : ℂ} (hx : x ∈ S) : x ∈ K := mem_closedBall_zero_iff.mpr (by linarith [hB x hx])
  apply squeeze_zero' (.of_forall fun _ => integral_nonneg (fun _ => sq_nonneg _)) (.of_forall ?_) hm
  intro n
  have he : (∫ x in S, (smoothed u n x-u x)^2) = ∫ x in S, (smoothed g n x-g x)^2 := by
    apply integral_congr_ae
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℂ)) hS.measurableSet,
      ae_restrict_of_ae (s := S) hfg] with x hx hxe
    rw [hpt n hx,← hxe,show f x = u x from indicator_of_mem (hmem hx) u]
  rw [he]
  exact setIntegral_le_integral (hEi n) (.of_forall fun _ => sq_nonneg _)

end Muskat.Two
