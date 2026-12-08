import Muskat.One.ObstacleVariation

/-! # The source of a relaxed obstacle minimizer

A supporting linear functional gives a density between zero and the prescribed
source. Equality at the minimizer identifies the density on its positive set.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff
namespace Muskat.Proof

private def penalty (b u : RealField) : ℝ := inner ℝ b (Lp.posPart u)

private theorem posPart_smul {r : ℝ} (hr : 0 ≤ r) (u : RealField) :
    Lp.posPart (r • u) = r • Lp.posPart u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart (r • u), Lp.coeFn_smul r u, Lp.coeFn_smul r (Lp.posPart u),
    Lp.coeFn_posPart u] with z h₁ h₂ h₃ h₄
  simp only [Pi.smul_apply,smul_eq_mul] at *
  rw [h₁,h₂,h₃,h₄,mul_max_of_nonneg _ _ hr,mul_zero]

private theorem posPart_of_nonneg {u : RealField} (hu : 0 ≤ u) : Lp.posPart u = u := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart u,(Lp.coeFn_nonneg _).mpr hu] with z h₁ h₂
  exact h₁.trans (max_eq_left h₂)

private theorem posPart_of_nonpos {u : RealField} (hu : u ≤ 0) : Lp.posPart u = 0 := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_posPart u,(Lp.coeFn_le _ _).mpr hu,Lp.coeFn_zero ℝ 2 (volume : Measure ℂ)]
    with z h₁ h₂ h₃
  change u z ≤ (0 : RealField) z at h₂
  change (0 : RealField) z = 0 at h₃
  rw [h₃] at h₂
  exact (h₁.trans (max_eq_right h₂)).trans h₃.symm

private theorem penalty_smul (b : RealField) {r : ℝ} (hr : 0 ≤ r) (u : RealField) :
    penalty b (r • u) = r * penalty b u := by
  simp only [penalty,posPart_smul hr,real_inner_smul_right]

private theorem penalty_add {b : RealField} (hb : 0 ≤ b) (u w : RealField) :
    penalty b (u+w) ≤ penalty b u + penalty b w := by
  have H := lp_posPart_convex u w (a := 1) (b := 1) zero_le_one zero_le_one
  simp only [one_smul] at H
  exact (lp_inner_mono hb H).trans_eq (inner_add_right ..)

private theorem penalty_norm_bound (b u : RealField) : penalty b u ≤ ‖b‖ * ‖u‖ := by
  apply (real_inner_le_norm b (Lp.posPart u)).trans
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa [Lp.posPart] using Lp.lipschitzWith_pos_part.norm_compLp_le (max_eq_right le_rfl) u

/-- Convexity estimates the energy along the chord to any second point
of the affine Dirichlet class. -/
private theorem variational_chord {U : Opens ℂ} {l v d : EnergyPair} {b : RealField}
    (hb : 0 ≤ b) (hv : v ∈ affineEnergy U l)
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v)
    (hd : d ∈ dirichletSpace U) :
    penalty b v.1 - inner ℝ v.2 d.2 ≤ penalty b (v.1+d.1) := by
  let Q := ‖d.2‖^2
  have step {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
      0 ≤ inner ℝ v.2 d.2 + penalty b (v.1+d.1) - penalty b v.1 + r*Q/2 := by
    have hm : v+r • d ∈ affineEnergy U l := by
      change v+r • d-l ∈ dirichletSpace U
      rw [show v+r • d-l = (v-l)+r • d by abel]
      exact (dirichletSpace U).add_mem hv ((dirichletSpace U).smul_mem _ hd)
    have h := isMinOn_iff.mp hmin _ hm
    change ‖v.2‖^2/2 + penalty b v.1 ≤ ‖v.2+r • d.2‖^2/2 + penalty b (v.1+r • d.1) at h
    have he : v.1+r • d.1 = (1-r) • v.1 + r • (v.1+d.1) := by
      simp only [sub_smul,one_smul,smul_add]; abel
    have H := penalty_add hb ((1-r) • v.1) (r • (v.1+d.1))
    rw [← he,penalty_smul b (sub_nonneg.mpr hr1),penalty_smul b hr.le] at H
    rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr] at h
    apply nonneg_of_mul_nonneg_right _ hr
    dsimp [Q]
    nlinarith only [H,h]
  let A := inner ℝ v.2 d.2 + penalty b (v.1+d.1) - penalty b v.1
  have hc : Continuous (fun r : ℝ => A+r*Q/2) := by fun_prop
  have ht : Tendsto (fun r : ℝ => A+r*Q/2) (𝓝[>] 0) (𝓝 A) := by
    simpa only [zero_mul,zero_div,add_zero] using
      (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hA := ge_of_tendsto ht (by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (show (0:ℝ)<1 by norm_num))] with r hr hr'
    exact step hr (le_of_lt (show r < 1 from hr')))
  dsimp [A] at hA
  linarith

private theorem support_chord {U : Opens ℂ} {l v : EnergyPair} {b : RealField}
    (hb : 0 ≤ b) (hv : v ∈ affineEnergy U l)
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v)
    (a : ℝ) (d : EnergyPair) (hd : d ∈ dirichletSpace U) :
    a * penalty b v.1 - inner ℝ v.2 d.2 ≤ penalty b (a • v.1 + d.1) := by
  by_cases ha : a ≤ 1
  · have H := variational_chord hb hv hmin hd
    have h := penalty_add hb ((1-a) • v.1) (a • v.1+d.1)
    rw [show (1-a) • v.1 + (a • v.1+d.1) = v.1+d.1 by
      simp only [sub_smul,one_smul]; abel,penalty_smul b (sub_nonneg.mpr ha)] at h
    linarith
  · have ha' : 0 < a := by linarith
    have h := variational_chord hb hv hmin ((dirichletSpace U).smul_mem a⁻¹ hd)
    change penalty b v.1 - inner ℝ v.2 (a⁻¹ • d.2) ≤ penalty b (v.1+a⁻¹ • d.1) at h
    have H := mul_le_mul_of_nonneg_left h ha'.le
    rw [← penalty_smul b ha'.le,smul_add,smul_inv_smul₀ ha'.ne',real_inner_smul_right] at H
    field_simp [ha'.ne'] at H ⊢
    linarith

private theorem nonneg_of_dual_cone {w : RealField}
    (h : ∀ q : RealField, 0 ≤ q → 0 ≤ inner ℝ w q) : 0 ≤ w := by
  let q := Lp.negPart w
  have hn := h q (lp_posPart_nonneg (-w))
  have hinner : inner ℝ w q = -inner ℝ q q := by
    simp only [MeasureTheory.L2.inner_def,← integral_neg]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_negPart_eq_max w] with z hz
    change inner ℝ (w z) (q z) = -inner ℝ (q z) (q z)
    change q z = max (-w z) 0 at hz
    rw [hz]
    rcases le_total (w z) 0 with hw | hw
    · simp [max_eq_left (neg_nonneg.mpr hw),sq]
    · simp [max_eq_right (neg_nonpos.mpr hw)]
  rw [hinner,real_inner_self_eq_norm_sq] at hn
  have hq : q = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖q‖])
  apply (Lp.coeFn_nonneg _).mp
  have he := Lp.coeFn_negPart_eq_max w
  change ⇑q =ᵐ[volume] _ at he
  rw [hq] at he
  filter_upwards [he,Lp.coeFn_zero ℝ 2 (volume : Measure ℂ)] with z hz h₀
  change (0 : RealField) z = 0 at h₀
  change 0 ≤ w z
  rw [h₀] at hz
  linarith [le_max_left (-w z) 0]

private abbrev SourceSpace := ℝ × EnergyPair

set_option maxHeartbeats 800000 in
/-- The subgradient is represented by an L² density in the order interval
[0,b]. It saturates the positive-part penalty at the minimizer and represents
the weak Laplacian in every zero-trace direction. -/
theorem relaxed_source {U : Opens ℂ} {l v : EnergyPair} {b : RealField}
    (hb : 0 ≤ b) (hv : v ∈ affineEnergy U l)
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v) :
    ∃ h : RealField, 0 ≤ h ∧ h ≤ b ∧ inner ℝ h v.1 = inner ℝ b (Lp.posPart v.1) ∧
      ∀ d ∈ dirichletSpace U, inner ℝ h d.1 = -inner ℝ v.2 d.2 := by
  let Z := (⊤ : Submodule ℝ ℝ).prod (dirichletSpace U)
  let F : SourceSpace →ₗ[ℝ] ℝ := {
    toFun := fun x => x.1 * penalty b v.1 - inner ℝ v.2 x.2.2
    map_add' := by
      intro x y
      change (x.1+y.1)*_ - inner ℝ v.2 (x.2.2+y.2.2) = _+_
      rw [inner_add_right,add_mul]; ring
    map_smul' := by
      intro r x
      change r*x.1*_ - inner ℝ v.2 (r • x.2.2) = r*_
      rw [real_inner_smul_right]; ring }
  let P (x : SourceSpace) := penalty b (x.1 • v.1 + x.2.1)
  obtain ⟨G,hext,hdom⟩ := exists_extension_of_le_sublinear (F.toPMap Z) P (by
    intro r hr x
    change penalty b ((r*x.1) • v.1+r • x.2.1) = _
    rw [mul_smul,← smul_add,penalty_smul b hr.le]) (by
    intro x y
    change penalty b ((x.1+y.1) • v.1 + (x.2.1+y.2.1)) ≤ _
    rw [add_smul,show x.1 • v.1+y.1 • v.1+(x.2.1+y.2.1) =
      (x.1 • v.1+x.2.1)+(y.1 • v.1+y.2.1) by abel]
    exact penalty_add hb _ _) (fun x => support_chord hb hv hmin x.val.1 x.val.2 x.property.2)
  let T : SourceSpace →ₗ[ℝ] RealField := {
    toFun := fun x => x.1 • v.1 + x.2.1
    map_add' := by
      intro x y
      change (x.1+y.1) • v.1+(x.2.1+y.2.1) = _+_
      rw [add_smul]; abel
    map_smul' := by
      intro r x
      change (r*x.1) • v.1 + r • x.2.1 = r • _
      rw [mul_smul,smul_add] }
  have hP₀ : penalty b 0 = 0 := by simp [penalty,posPart_of_nonneg (le_refl (0 : RealField))]
  have ker (x : SourceSpace) (hx : T x = 0) : G x = 0 := by
    have H := hdom x
    have H' := hdom (-x)
    change G x ≤ penalty b (T x) at H
    change G (-x) ≤ penalty b (T (-x)) at H'
    rw [hx,hP₀] at H
    rw [map_neg,map_neg,hx,neg_zero,hP₀] at H'
    exact le_antisymm H (neg_nonpos.mp H')
  let J : RealField →ₗ[ℝ] SourceSpace := (LinearMap.inr ℝ ℝ EnergyPair).comp (LinearMap.inl ℝ _ _)
  let g := G.comp J
  have repr (x : SourceSpace) : g (T x) = G x := by
    have H := ker (J (T x) - x) (by rw [map_sub]; change (0:ℝ) • v.1+T x-T x=0; simp)
    change G (J (T x)-x) = 0 at H
    exact sub_eq_zero.mp ((map_sub G _ _).symm.trans H)
  have bd (u : RealField) : g u ≤ penalty b u := by
    have H := hdom (J u)
    change g u ≤ penalty b (0 • v.1+u) at H
    simpa only [zero_smul,zero_add] using H
  have hn (u : RealField) : ‖g u‖ ≤ ‖b‖ * ‖u‖ := by
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · have h := (bd (-u)).trans (penalty_norm_bound b (-u))
      rw [map_neg,norm_neg] at h
      linarith
    · exact (bd u).trans (penalty_norm_bound b u)
  let g' := g.mkContinuous ‖b‖ hn
  let h := (toDual ℝ RealField).symm g'
  have hg (u : RealField) : inner ℝ h u = g u := toDual_symm_apply
  have hnon (u : RealField) (hu : 0 ≤ u) : 0 ≤ g u := by
    have H := bd (-u)
    simpa [map_neg,penalty,posPart_of_nonpos (neg_nonpos.mpr hu)] using H
  refine ⟨h,nonneg_of_dual_cone (fun u hu => (hg u).symm ▸ hnon u hu),?_,?_,?_⟩
  · apply sub_nonneg.mp
    apply nonneg_of_dual_cone
    intro u hu
    rw [inner_sub_left,hg,sub_nonneg]
    simpa only [penalty,posPart_of_nonneg hu] using bd u
  · have H := hext ⟨(1,(0 : EnergyPair)),⟨Submodule.mem_top, (dirichletSpace U).zero_mem⟩⟩
    change G (1,0) = 1 * penalty b v.1 - inner ℝ v.2 0 at H
    rw [← repr (1,0)] at H
    change g ((1:ℝ) • v.1 + 0) = _ at H
    rw [hg]
    simpa only [one_smul,add_zero,one_mul,inner_zero_right,sub_zero,penalty] using H
  · intro d hd
    have H := hext ⟨(0,d),⟨Submodule.mem_top,hd⟩⟩
    change G (0,d) = 0 * penalty b v.1 - inner ℝ v.2 d.2 at H
    rw [← repr (0,d)] at H
    change g ((0:ℝ) • v.1+d.1) = _ at H
    rw [hg]
    simpa only [zero_smul,zero_add,zero_mul,zero_sub] using H

end Muskat.Proof
