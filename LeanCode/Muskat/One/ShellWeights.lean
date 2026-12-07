module

public import Muskat.One.RadialScale
public import Muskat.Analysis.PoissonShell

@[expose] public section

/-! Scale-uniform shell estimates above the pressure boundary. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

/-- Every fixed real power of the phase-corrected stretch has a bounded shell integral
relative to its value one scale below the same horizontal line. -/
theorem corrected_shell_weight {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    (s : ℝ) :
    let b := (arctan mR-arctan mL)/π
    ∃ r > 0, ∀ y t : ℝ, 0 < y → y ≤ r → 0 < t → t ≤ y →
      (∫ x in Icc (-(2*y)) (2*y), Real.exp (s*(C.logCorrection b ⟨x,-t⟩).re)) ≤
        40*π*y * Real.exp (s*(C.logCorrection b ⟨0,-(t+y)⟩).re) := by
  intro b
  let θ := arctan mR
  let W := C.logCorrection b
  let E (z : ℂ) := Complex.exp ((s : ℂ)*(W z-(θ : ℂ)*Complex.I))
  let M (z : ℂ) := Real.exp (s*(W z).re)
  have he (z : ℂ) : (E z).re = M z * Real.cos (s*((W z).im-θ)) := by
    simp [E,M,Complex.exp_re,Complex.mul_re,Complex.mul_im]
  have heb (z : ℂ) : (E z).re ≤ M z := by
    rw [he]; simpa using mul_le_mul_of_nonneg_left (Real.cos_le_one _) (Real.exp_pos _).le
  have ha (z : ℂ) (hz : z.im < 0) : AnalyticAt ℂ W z := by
    apply DifferentiableOn.analyticAt (s := {w : ℂ | w.im < 0}) _ ((isOpen_lt Complex.continuous_im continuous_const).mem_nhds hz)
    exact fun w hw => (C.logCorrection_hasDerivAt b hw).differentiableAt.differentiableWithinAt
  have heA (z : ℂ) (hz : z.im < 0) : AnalyticAt ℂ E z :=
    analyticAt_cexp.comp (analyticAt_const.mul ((ha z hz).sub analyticAt_const))
  have hlim : Tendsto (fun z => (W z).im) (𝓝[{w : ℂ | w.im < 0}] 0) (𝓝 θ) := by
    simpa [W,C.logCorrection_im,b,θ] using C.derivative_phase hg hs
  obtain ⟨d,hd,hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim
    (π/3 / (|s|+1)) (by positivity)
  have hpos (z : ℂ) (hz : z.im < 0) (hdz : ‖z‖ < d) : M z ≤ 2*(E z).re := by
    have H := hδ hz (by simpa using hdz)
    rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at H
    have hc : |s*((W z).im-θ)| ≤ π/3 := by rw [abs_mul]; nlinarith [abs_nonneg ((W z).im-θ)]
    have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (show π/3 ≤ π by linarith [Real.pi_pos]) hc
    rw [Real.cos_abs,Real.cos_pi_div_three] at hh
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left hh (Real.exp_pos (s*(W z).re)).le]
  refine ⟨d/102, by positivity, ?_⟩
  intro y t hy hyr ht hty
  let T (w : ℂ) := w - (t : ℂ)*Complex.I
  have hTm (z : ℂ) (h : z.im ≤ 0) : (T z).im < 0 := by simp [T]; linarith
  have hTb (z : ℂ) (h : ‖z‖ ≤ 100*y) : ‖T z‖ < d := by
    have H := norm_sub_le z ((t : ℂ)*Complex.I)
    simp [abs_of_pos ht] at H
    dsimp [T]; linarith
  let u (w : ℂ) := (E (T w)).re
  have hc : ContinuousOn u {w : ℂ | w.im ≤ 0} := fun w hw =>
    (Complex.continuous_re.continuousAt.comp ((heA _ (hTm w hw)).continuousAt.comp
      ((continuous_id.sub continuous_const).continuousAt))).continuousWithinAt
  have hu : HarmonicOnNhd u {w : ℂ | w.im < 0 ∧ ‖w‖ < 100*y} := fun w hw =>
    ((heA _ (hTm w hw.1.le)).comp (f := T) (by dsimp [T]; fun_prop)).harmonicAt_re
  have HH := halfDisk_boundary_integral_le hy hu hc (fun w h h' => by
    have H := hpos (T w) (hTm w h) (hTb w h')
    change 0 ≤ (E (T w)).re
    linarith [Real.exp_pos (s*(W (T w)).re)])
  let I := Icc (-(2*y)) (2*y)
  have hcM : Continuous (fun x : ℝ => M ⟨x,-t⟩) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hm := ha (⟨x,-t⟩ : ℂ) (by simpa)
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp (hm.continuousAt.comp (f := fun w : ℝ => (⟨w,-t⟩ : ℂ))
        ((Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt))))
  have hcu : Continuous (fun x : ℝ => u x) := hc.comp_continuous Complex.continuous_ofReal (fun _ => le_refl (0 : ℝ))
  have hMle : (∫ x in I, M ⟨x,-t⟩) ≤ ∫ x in I, 2*u x := by
    apply setIntegral_mono_on (hcM.continuousOn.integrableOn_compact isCompact_Icc) ((hcu.const_mul 2).continuousOn.integrableOn_compact isCompact_Icc) measurableSet_Icc
    intro x hx
    have H := hpos (T x) (hTm _ (le_refl _)) (hTb _ (by
      simp only [Complex.norm_real,Real.norm_eq_abs]
      exact (abs_le.mpr hx).trans (by linarith)))
    have heq : T x = ⟨x,-t⟩ := by apply Complex.ext <;> simp [T]
    exact (heq ▸ H : M ⟨x,-t⟩ ≤ 2*(E ⟨x,-t⟩).re) |>.trans_eq (by rw [← heq])
  rw [integral_const_mul] at hMle
  have heq : T ⟨0,-y⟩ = ⟨0,-(t+y)⟩ := by apply Complex.ext <;> simp [T] <;> ring
  change _ ≤ 20 * π * y * (E (T ⟨0,-y⟩)).re at HH
  rw [heq] at HH
  change (∫ x in I, M ⟨x,-t⟩) ≤ 40*π*y*M ⟨0,-(t+y)⟩
  change (∫ x in I, u ↑x) ≤ _ at HH
  linarith [mul_le_mul_of_nonneg_left (heb ⟨0,-(t+y)⟩) (show 0 ≤ 20*π*y by positivity)]

/-- The two horizontal shell segments at scale y. -/
def shell (y : ℝ) : Set ℝ := Icc (-(2*y)) (2*y) ∩ {x | y ≤ |x|}

theorem shell_measurable (y : ℝ) : MeasurableSet (shell y) :=
  measurableSet_Icc.inter (isClosed_le continuous_const continuous_abs).measurableSet

theorem logCorrection_re_general (b : ℝ) (z : ℂ) :
    (C.logCorrection b z).re = Real.log ‖deriv C.F z‖ - b*Real.log ‖z‖ := by
  simp [logCorrection,Complex.mul_re,Complex.log_re]

/-- Every fixed real power of the actual chart stretch satisfies a uniform
shell estimate on interior horizontal translates of the boundary. -/
theorem derivative_shell_weight {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR)
    (s : ℝ) :
    ∃ K > 0, ∃ r > 0, ∀ y t : ℝ, 0 < y → y ≤ r → 0 < t → t ≤ y →
      (∫ x in shell y, ‖deriv C.F (⟨x,-t⟩ : ℂ)‖^s) ≤
        K*y*‖deriv C.F (⟨0,-(t+y)⟩ : ℂ)‖^s := by
  let b := (arctan mR-arctan mL)/π
  let K := Real.exp (|s*b| * Real.log 3)
  obtain ⟨r,hr,hcorr⟩ := C.corrected_shell_weight hg hs s
  refine ⟨40*π*K, by dsimp [K]; positivity,r,hr,?_⟩
  intro y t hy hyr ht hty
  let z (x : ℝ) : ℂ := ⟨x,-t⟩
  let c : ℂ := ⟨0,-(t+y)⟩
  let Q (w : ℂ) := Real.exp (s*(C.logCorrection b w).re)
  let A := Real.exp ((s*b)*Real.log ‖c‖)
  have hc : ‖c‖ = t+y := by
    have H : c = -((t+y : ℝ) : ℂ)*Complex.I := by apply Complex.ext <;> simp [c]
    rw [H,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (add_pos ht hy),Complex.norm_I,mul_one]
  have e (w : ℂ) (hw : w.im < 0) : ‖deriv C.F w‖^s = Q w * Real.exp ((s*b)*Real.log ‖w‖) := by
    have hn : 0 < ‖deriv C.F w‖ := norm_pos_iff.mpr (fun he => (C.deriv_re w hw).ne' (congrArg Complex.re he))
    unfold Q
    rw [Real.rpow_def_of_pos hn,C.logCorrection_re_general,← Real.exp_add]
    congr 1; ring
  have HC (x : ℝ) (hx : x ∈ shell y) : Real.exp ((s*b)*Real.log ‖z x‖) ≤ K*A := by
    have hl := (show y ≤ |x| from hx.2).trans (Complex.abs_re_le_norm (z x))
    have hu : ‖z x‖ ≤ 3*y := by
      have hh := Complex.norm_le_abs_re_add_abs_im (z x)
      simp only [z,abs_neg,abs_of_pos ht] at hh
      linarith [(abs_le.mpr hx.1 : |x| ≤ 2*y)]
    have hcpos : 0 < ‖c‖ := hc.symm ▸ add_pos ht hy
    have hzpos := hy.trans_le hl
    have h₁ : ‖z x‖ ≤ 3*‖c‖ := by rw [hc]; linarith
    have h₂ : ‖c‖ ≤ 3*‖z x‖ := by rw [hc]; linarith
    have H1 := Real.log_le_log hzpos h₁
    have H2 := Real.log_le_log hcpos h₂
    rw [Real.log_mul (by norm_num) hcpos.ne'] at H1
    rw [Real.log_mul (by norm_num) hzpos.ne'] at H2
    have hlog : |Real.log ‖z x‖ - Real.log ‖c‖| ≤ Real.log 3 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [show K*A = Real.exp (|s*b| * Real.log 3 + (s*b)*Real.log ‖c‖) by simp [K,A,Real.exp_add]]
    apply Real.exp_le_exp.mpr
    have h := (le_abs_self ((s*b)*(Real.log ‖z x‖-Real.log ‖c‖))).trans
      ((abs_mul _ _).trans_le (mul_le_mul_of_nonneg_left hlog (abs_nonneg _)))
    linarith
  let I := Icc (-(2*y)) (2*y)
  have hcz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hCQ : Continuous (Q ∘ z) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have ha := (C.logCorrection_hasDerivAt b (z := z x) (by change -t < 0; linarith)).continuousAt
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.mul
      (Complex.continuous_re.continuousAt.comp (ha.comp hcz.continuousAt)))
  have hCD : Continuous (fun x => ‖deriv C.F (z x)‖^s) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hz : (z x).im < 0 := neg_lt_zero.mpr ht
    have hh := ((C.analytic.deriv _ hz).continuousAt.comp hcz.continuousAt).norm
    exact hh.rpow_const (Or.inl (norm_ne_zero_iff.mpr (fun he => (C.deriv_re _ hz).ne' (congrArg Complex.re he))))
  have hI : IntegrableOn (Q ∘ z) I := hCQ.continuousOn.integrableOn_compact isCompact_Icc
  have hQ : 0 ≤ᵐ[volume.restrict I] Q ∘ z := ae_of_all _ (fun x => (Real.exp_pos _).le)
  have hden := hcorr y t hy hyr ht hty
  change (∫ x in I, (Q ∘ z) x) ≤ 40 * π * y * Q c at hden
  calc
    _ ≤ ∫ x in shell y, (K*A)*(Q ∘ z) x := by
      apply setIntegral_mono_on ((hCD.continuousOn.integrableOn_compact isCompact_Icc).mono_set inter_subset_left)
        ((hCQ.const_mul (K*A)).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set inter_subset_left) (shell_measurable _)
      intro x hx
      rw [e (z x) (neg_lt_zero.mpr ht)]
      simpa only [Function.comp_apply,mul_comm (K*A)] using
        mul_le_mul_of_nonneg_left (HC x hx) (Real.exp_pos _).le
    _ ≤ (K*A)*(40*π*y*Q c) := by
      rw [integral_const_mul]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      exact (setIntegral_mono_set hI hQ (ae_of_all _ (fun _ hx => hx.1))).trans hden
    _ = _ := by
      rw [e c (neg_lt_zero.mpr (add_pos ht hy))]
      dsimp [A]; ring

/-- The direct shell estimate in physical-radius form. At a fixed pressure scale
the bound holds uniformly on all sufficiently shallow interior translates. -/
theorem square_shell_bound {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ C₁ > 0, ∃ r > 0, ∀ y : ℝ, 0 < y → y ≤ r → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x in shell y, ‖deriv C.F (⟨x,-t⟩ : ℂ)‖^2) ≤ C₁*C.rayRadius y^2/y := by
  obtain ⟨K,hK,r₁,hr₁,hweight⟩ := C.derivative_shell_weight hg hs 2
  obtain ⟨k,hk,A,hA,r₂,hr₂,hcomp⟩ := C.rayRadius_comparable hg hs
  refine ⟨4*K/k^2,by positivity,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro y hy hyr
  let c : ℂ := ⟨0,-y⟩
  have hc : c = -(y : ℂ)*Complex.I := by apply Complex.ext <;> simp [c]
  have hd : 0 < ‖deriv C.F c‖ := norm_pos_iff.mpr (fun he =>
    (C.deriv_re c (neg_lt_zero.mpr hy)).ne' (congrArg Complex.re he))
  let T (t : ℝ) : ℂ := ⟨0,-(t+y)⟩
  have hT : Continuous T := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_id.add continuous_const).neg)
  have he : T 0 = c := by simp [T,c]
  have hct : ContinuousAt (fun t => ‖deriv C.F (T t)‖) 0 :=
    (C.analytic.deriv _ (by rw [he]; exact neg_lt_zero.mpr hy)).continuousAt.norm.comp hT.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv C.F (T t)‖ < 2*‖deriv C.F c‖ :=
    hct (Iio_mem_nhds (by change ‖deriv C.F (T 0)‖ < _; rw [he]; linarith))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy), nhdsWithin_le_nhds hev]
    with t ht ht' hdt
  change 0 < t at ht
  change t < y at ht'
  have H := hweight y t hy (hyr.trans (min_le_left _ _)) ht ht'.le
  simp only [Real.rpow_two] at H
  have comp := (hcomp y hy (hyr.trans (min_le_right _ _))).1
  rw [← hc] at comp
  have sq := (sq_le_sq₀ (show 0 ≤ k*(y*‖deriv C.F c‖) by positivity) (le_trans (by positivity) comp)).mpr comp
  have hsq := (sq_le_sq₀ (norm_nonneg _) (show 0 ≤ 2*‖deriv C.F c‖ by positivity)).mpr hdt.le
  apply H.trans
  change K*y*‖deriv C.F (T t)‖^2 ≤ _
  rw [le_div_iff₀ hy, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hk)]
  nlinarith only [mul_le_mul_of_nonneg_left hsq (show 0 ≤ K*y^2*k^2 by positivity),
    mul_le_mul_of_nonneg_left sq (show 0 ≤ 4*K by positivity)]

/-- The reciprocal shell estimate, valid on positive-height translates before
taking any derivative trace on the real axis. -/
theorem inverse_square_shell_bound {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ C₁ > 0, ∃ r > 0, ∀ y : ℝ, 0 < y → y ≤ r → ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (∫ x in shell y, (‖deriv C.F (⟨x,-t⟩ : ℂ)‖^2)⁻¹) ≤ C₁*y^3/C.rayRadius y^2 := by
  obtain ⟨K,hK,r₁,hr₁,hweight⟩ := C.derivative_shell_weight hg hs (-2)
  obtain ⟨k,hk,A,hA,r₂,hr₂,hcomp⟩ := C.rayRadius_comparable hg hs
  refine ⟨4*K*A^2,by positivity,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro y hy hyr
  let c : ℂ := ⟨0,-y⟩
  have hc : c = -(y : ℂ)*Complex.I := by apply Complex.ext <;> simp [c]
  have hd : 0 < ‖deriv C.F c‖ := norm_pos_iff.mpr (fun he =>
    (C.deriv_re c (neg_lt_zero.mpr hy)).ne' (congrArg Complex.re he))
  let T (t : ℝ) : ℂ := ⟨0,-(t+y)⟩
  have hT : Continuous T := Complex.equivRealProdCLM.symm.continuous.comp
    (continuous_const.prodMk (continuous_id.add continuous_const).neg)
  have he : T 0 = c := by simp [T,c]
  have hct : ContinuousAt (fun t => ‖deriv C.F (T t)‖) 0 :=
    (C.analytic.deriv _ (by rw [he]; exact neg_lt_zero.mpr hy)).continuousAt.norm.comp hT.continuousAt
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), ‖deriv C.F c‖/2 < ‖deriv C.F (T t)‖ :=
    hct (Ioi_mem_nhds (by change _ < ‖deriv C.F (T 0)‖; rw [he]; linarith))
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hy), nhdsWithin_le_nhds hev]
    with t ht ht' hdt
  change 0 < t at ht
  change t < y at ht'
  have H := hweight y t hy (hyr.trans (min_le_left _ _)) ht ht'.le
  simp only [Real.rpow_neg (norm_nonneg _),Real.rpow_two] at H
  have comp := (hcomp y hy (hyr.trans (min_le_right _ _))).2
  rw [← hc] at comp
  have H' : C.rayRadius y ≤ (2*A*y)*‖deriv C.F (T t)‖ := by
    nlinarith [mul_le_mul_of_nonneg_left hdt.le (mul_nonneg hA.le hy.le)]
  have hsquare := (sq_le_sq₀ (norm_nonneg (C.F (-(y:ℂ)*Complex.I)-C.F 0))
    (mul_nonneg (by positivity) (norm_nonneg _))).mpr H'
  have hr' : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have htD := (half_pos hd).trans hdt
  apply H.trans
  change K*y*(‖deriv C.F (T t)‖^2)⁻¹ ≤ _
  rw [← div_eq_mul_inv,div_le_div_iff₀ (sq_pos_of_pos htD) (sq_pos_of_pos hr')]
  change C.rayRadius y ^ 2 ≤ _ at hsquare
  nlinarith [mul_le_mul_of_nonneg_left hsquare (mul_nonneg hK.le hy.le)]

end Muskat.Proof.CornerChart
