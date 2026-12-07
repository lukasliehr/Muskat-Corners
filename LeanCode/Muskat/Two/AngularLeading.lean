module

public import Muskat.Two.AngularExpansion
public import Muskat.Two.AngularParity

@[expose] public section

/-! # Leading homogeneous transfer at large radius and its winding -/

set_option autoImplicit false
noncomputable section

open Set Filter Real Metric Complex MeasureTheory unitInterval Muskat.Proof
open scoped Topology

namespace Muskat.Two

theorem windingNumber_pos_smul {γ : C(I,ℂ)} (hcl : γ 0=γ 1) (hne : ∀ t, γ t ≠ 0) {c : ℝ} (hc : 0 < c) :
    windingNumber (c • γ) 0 = windingNumber γ 0 := by
  obtain ⟨L,hL⟩ := exists_isLogLiftOf γ hne
  let L' : C(I,ℂ) := L + ContinuousMap.const I (Real.log c:ℂ)
  have he (t : I) : Complex.exp (L' t) = (c • γ) t := by
    change Complex.exp (L t+(Real.log c:ℂ))=c • γ t
    rw [Complex.exp_add,hL,← Complex.ofReal_exp,Real.exp_log hc,Complex.real_smul,mul_comm]
  have hi := windingNumber_spec hcl hne (L:=L) (fun t => by simpa [shiftedCurve] using hL t)
  have hj := windingNumber_spec (γ:=c • γ) (q:=0) (by simp [hcl]) (fun t => smul_ne_zero hc.ne' (hne t))
    (L:=L') (fun t => by simpa [shiftedCurve] using he t)
  have hh : L' 1-L' 0=L 1-L 0 := by change L 1+(Real.log c:ℂ)-(L 0+(Real.log c:ℂ))=L 1-L 0;abel
  rw [hh,hi] at hj
  simpa using (congrArg Complex.im hj).symm

namespace AngularCone.LogSolution
open AngularRadial
variable {C : AngularCone} (S : C.LogSolution)

def traceLoop (t : ℝ) : C(I,ℂ) := C.slice S.value S.continuous t

theorem trace_closed (t : ℝ) : S.traceLoop t 0=S.traceLoop t 1 := by
  change S.value (logPoint t (C.theta 0))=S.value (logPoint t (C.theta 1))
  rw [C.theta_zero,C.theta_one,S.periodic]

/-- Group repeated degrees in the finite Hilbert expansion. After grouping,
each angular coefficient is a nonzero vector in its actual transfer space. -/
theorem grouped_expansion :
    ∃ (s : Finset ℝ) (Q : (k : ℝ) → C.Transfer k),
      (∀ k ∈ s, 0 < k ∧ Q k ≠ 0) ∧
      ∀ t, S.traceLoop t = ∑ k ∈ s, Real.exp (k*t) • (Q k).loop := by
  classical
  let z := (C.finite_frequencies S.power).toFinset
  let D := z.image C.frequency
  let q (k : ℝ) (i : C.Index) : C.Transfer k := if h : C.frequency i = k then h ▸ (S.coefficient i • C.transfer i) else 0
  let Q (k : ℝ) := ∑ i ∈ z,q k i
  let s := D.filter (fun k => Q k ≠ 0)
  refine ⟨s,Q,?_,?_⟩
  · intro k hk
    obtain ⟨hk,hn⟩ := Finset.mem_filter.mp hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact ⟨C.frequency_pos i,hn⟩
  · intro t
    ext x
    have hr : C.theta x ∈ Icc (-C.lowerAngle) (2*π-C.lowerAngle) := C.theta_range ▸ mem_range_self x
    have H := S.finite_expansion t (C.theta x) hr
    change S.value (logPoint t (C.theta x)) = _
    rw [H,ContinuousMap.coe_sum,Finset.sum_apply]
    change _ = ∑ k ∈ s,Real.exp (k*t) • (Q k).value (C.theta x)
    rw [Finset.sum_subset (s₁:=s) (s₂:=D) (Finset.filter_subset ..) (fun k hk hn => by
      have hh : Q k=0 := by simpa [s,hk] using hn
      rw [hh];change _ • (Transfer.valueLinear (C.theta x) (0:C.Transfer k)) = _;simp)]
    rw [← Finset.sum_fiberwise_of_maps_to (s:=z) (t:=D) (g:=C.frequency) (fun i hi => Finset.mem_image_of_mem _ hi)
      (fun i => (Real.exp (C.frequency i*t)*S.coefficient i) • (C.transfer i).value (C.theta x))]
    apply Finset.sum_congr rfl
    intro k hk
    change _ = Real.exp (k*t) • (Transfer.valueLinear (C.theta x) (∑ i ∈ z,q k i))
    rw [map_sum,Finset.smul_sum,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : C.frequency i=k
    · subst k
      simp only [q,dif_pos rfl,if_pos rfl,map_smul,smul_smul]
      rfl
    · simp [q,h]

/-- The largest active degree has the same winding as the full hydraulic
coordinate. Smaller powers vanish uniformly after normalization. -/
theorem leading_winding {s : Finset ℝ} {Q : (k : ℝ) → C.Transfer k}
    (hQ : ∀ k ∈ s,Q k ≠ 0) (hs : s.Nonempty)
    (h : ∀ t, S.traceLoop t=∑ k ∈ s,Real.exp (k*t) • (Q k).loop)
    (hwind : ∀ t, windingNumber (S.traceLoop t) 0=1) :
    windingNumber (Q (s.max' hs)).loop 0=1 := by
  classical
  let K := s.max' hs
  have hK : K ∈ s := s.max'_mem hs
  let F (t : ℝ) : C(I,ℂ) := Real.exp (-K*t) • S.traceLoop t
  have ht (t : ℝ) : F t = (∑ k ∈ s.erase K, Real.exp ((k-K)*t) • (Q k).loop)+(Q K).loop := by
    dsimp only [F];rw [h t,Finset.smul_sum]
    simp_rw [smul_smul,← Real.exp_add,show ∀ k : ℝ, -K*t+k*t=(k-K)*t by intro k;ring]
    rw [← Finset.sum_erase_add s (fun k => Real.exp ((k-K)*t) • (Q k).loop) hK]
    simp
  have hi (k : ℝ) (hk : k ∈ s.erase K) : Tendsto (fun t : ℝ => Real.exp ((k-K)*t) • (Q k).loop) atTop (𝓝 0) := by
    have hlt : k < K := lt_of_le_of_ne (s.le_max' k (Finset.mem_of_mem_erase hk)) (Finset.ne_of_mem_erase hk)
    have hE := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (sub_neg.mpr hlt))
    have h₀ : (0:ℝ) • (Q k).loop = 0 := by ext x;change (0:ℝ) • (Q k).loop x=0;simp
    simpa only [h₀,Function.comp_def,id_eq] using hE.smul_const ((Q k).loop)
  have hlim : Tendsto F atTop (𝓝 (Q K).loop) := by
    have H := (tendsto_finsetSum (s.erase K) hi).add_const (Q K).loop
    exact (by simpa using H : Tendsto (fun t => (∑ k ∈ s.erase K,Real.exp ((k-K)*t) • (Q k).loop)+(Q K).loop) atTop (𝓝 (Q K).loop)).congr (fun t => (ht t).symm)
  obtain ⟨x₀,_,hmin⟩ := isCompact_univ.exists_isMinOn (univ_nonempty : (univ:Set I).Nonempty) (Q K).loop.continuous.norm.continuousOn
  have hz : 0 < ‖(Q K).loop x₀‖ := norm_pos_iff.mpr ((Q K).value_ne (hQ K hK) _)
  obtain ⟨t,htt⟩ := (hlim.eventually (ball_mem_nhds _ hz)).exists
  have close (x : I) : ‖F t x-(Q K).loop x‖ < ‖(Q K).loop x-0‖ := by
    rw [sub_zero]
    exact (((F t-(Q K).loop).norm_coe_le_norm x).trans_lt (mem_ball_iff_norm.mp htt)).trans_le (hmin (mem_univ x))
  have hft : F t 0=F t 1 := by simp [F,S.trace_closed]
  have ew := windingNumber_eq_of_dist_lt (Q K).loop_closed hft close
  have hne (x : I) : S.traceLoop t x ≠ 0 := by
    intro hx
    have H := close x
    simp [F,hx] at H
  exact ew.trans ((windingNumber_pos_smul (S.trace_closed t) hne (Real.exp_pos _)).trans (hwind t))

end AngularCone.LogSolution
end Muskat.Two
