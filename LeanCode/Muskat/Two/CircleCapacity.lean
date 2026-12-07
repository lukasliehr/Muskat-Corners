module

public import Muskat.Two.WeakChain
public import Muskat.Analysis.DiskJacobian

@[expose] public section

/-! A continuous H¹ function taking the value one on every circle of a
fixed nonempty annulus has a definite local H¹ norm. The estimate uses
one-dimensional integration on circles and smooth approximation. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

theorem interval_eval_sq {f : ℝ → ℝ} (cf : ContDiff ℝ 1 f) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    f t^2 ≤ ∫ s in (0:ℝ)..1,2*f s^2+deriv f s^2 := by
  let d := deriv f
  let E (s : ℝ) := f s^2+d s^2
  have cd := cf.continuous_deriv (by decide)
  have cE : Continuous E := (cf.continuous.pow 2).add (cd.pow 2)
  let A := ∫ s in (0:ℝ)..1,E s
  have hdiff (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ 1) : |f t^2-f s^2| ≤ A := by
    let G (x : ℝ) := 2*f x*d x
    have dF (x : ℝ) : HasDerivAt (fun x => f x^2) (G x) x := by
      convert! ((cf.differentiable (by decide) x).hasDerivAt.pow 2) using 1; simp [G,d]
    have cG : Continuous G := (continuous_const.mul cf.continuous).mul cd
    have H := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => dF x) (cG.intervalIntegrable s t)
    rw [← H]
    rw [← Real.norm_eq_abs]
    apply (intervalIntegral.norm_integral_le_integral_norm (f := G) hst).trans
    apply (intervalIntegral.integral_mono_on hst (cG.norm.intervalIntegrable ..) (cE.intervalIntegrable ..) (fun x _ => ?_)).trans
      (intervalIntegral.integral_mono_interval hs hst ht (.of_forall fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)) (cE.intervalIntegrable ..))
    rw [Real.norm_eq_abs]
    apply abs_le.mpr
    dsimp only [G,E]; constructor <;> nlinarith [sq_nonneg (f x+d x),sq_nonneg (f x-d x)]
  have hp (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : f t^2 ≤ f s^2+A := by
    rcases le_total s t with h|h
    · linarith [(abs_le.mp (hdiff s t hs.1 h ht.2)).2]
    · linarith [(abs_le.mp (hdiff t s ht.1 h hs.2)).1]
  have H := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) zero_le_one intervalIntegrable_const
    (((cf.continuous.pow 2).add (continuous_const (y := A))).intervalIntegrable ..) hp
  change (∫ _ : ℝ in 0..1, f t^2) ≤ ∫ s in (0:ℝ)..1, f s^2+A at H
  have hf₂ : IntervalIntegrable (fun s => f s^2) volume 0 1 := (cf.continuous.pow 2).intervalIntegrable ..
  have hd₂ : IntervalIntegrable (fun s => d s^2) volume 0 1 := (cd.pow 2).intervalIntegrable ..
  rw [intervalIntegral.integral_const,intervalIntegral.integral_add hf₂ (intervalIntegrable_const (c := A)),
    intervalIntegral.integral_const] at H
  simp only [sub_zero,smul_eq_mul,one_mul] at H
  dsimp only [A,E] at H
  rw [intervalIntegral.integral_add hf₂ hd₂] at H
  rw [intervalIntegral.integral_add (f := fun s => 2*f s^2) (g := fun s => deriv f s^2) (hf₂.const_mul 2) hd₂,
    intervalIntegral.integral_const_mul]
  linarith

theorem diskParam_surjective (c : ℂ) {r : ℝ} (hr : 0 < r) {z : ℂ} (hz : z ∈ sphere c r) :
    ∃ t ∈ Icc (0:ℝ) 1,diskParam c ⟨r,t⟩ = z := by
  have hI : circleMap c r '' Ioc (-Real.pi) (-Real.pi+2*Real.pi) = sphere c r := by
    rw [(periodic_circleMap c r).image_Ioc Real.two_pi_pos,range_circleMap,abs_of_pos hr]
  obtain ⟨θ,hθ,hz⟩ := hI.symm ▸ hz
  let t := (θ+Real.pi)/(2*Real.pi)
  have hp := Real.two_pi_pos
  refine ⟨t,⟨div_nonneg (by linarith [hθ.1]) hp.le,(div_le_one hp).mpr (by linarith [hθ.2])⟩,?_⟩
  rw [diskParam_eq,show 2*Real.pi*t-Real.pi=θ by dsimp only [t]; field_simp; ring]
  exact hz

def ringCost (b : ℝ) := 2+2*(2*Real.pi*b)^2

theorem smooth_ring_cost {w : ℂ → ℝ} (hw : ContDiff ℝ 1 w) (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hit : ∀ r ∈ Icc a b, ∃ z ∈ sphere c r, (1/2:ℝ) ≤ |w z|) :
    (b-a)*(2*Real.pi*a)/4 ≤ ringCost b * ∫ z in closedBall c b, w z^2+(spatialD 1 w z)^2+(spatialD Complex.I w z)^2 := by
  let G (z : ℂ) := w z^2+(spatialD 1 w z)^2+(spatialD Complex.I w z)^2
  have cg : Continuous G := ((hw.continuous.pow 2).add (((hw.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2)).add
    (((hw.continuous_fderiv (by decide)).clm_apply continuous_const).pow 2)
  have non (z) : 0 ≤ G z := by dsimp only [G]; positivity
  let P (r t : ℝ) := diskParam c ⟨r,t⟩
  have dP (r t) : HasDerivAt (P r) (r • ((2*Real.pi) • (unitDirection t*Complex.I))) t := ((unitDirection_deriv t).const_smul r).const_add c
  have hG (r : ℝ) : Continuous (fun t => G (P r t)) := cg.comp (continuous_iff_continuousAt.mpr fun t => (dP r t).continuousAt)
  let E (r : ℝ) := ∫ t in (0:ℝ)..1,(2*Real.pi*r)*G (P r t)
  have cE : Continuous E := by
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_const
    change Continuous (fun p : ℝ × ℝ => (2*Real.pi*p.1)*G (diskParam c ⟨p.1,p.2⟩))
    exact (continuous_const.mul continuous_fst).mul (cg.comp ((diskParam_smooth c).continuous.comp Complex.equivRealProdCLM.symm.continuous))
  have lower (r : ℝ) (hr : r ∈ Icc a b) : 2*Real.pi*a/4 ≤ ringCost b*E r := by
    have hrp := ha.trans_le hr.1
    let f := w ∘ P r
    have cs : ContDiff ℝ 1 (P r) := by
      change ContDiff ℝ 1 (fun t => c+r • unitDirection t)
      exact contDiff_const.add ((contDiff_const (c := r)).smul (unitDirection_smooth.of_le (by decide)))
    have cf : ContDiff ℝ 1 f := hw.comp cs
    obtain ⟨z,hz,hval⟩ := hit r hr
    obtain ⟨t,ht,he⟩ := diskParam_surjective c hrp hz
    have ht' : (1/4:ℝ) ≤ f t^2 := by change _ ≤ w (diskParam c ⟨r,t⟩)^2; rw [he]; nlinarith [sq_abs (w z),sq_nonneg (|w z|-1/2)]
    have hd (t) : (deriv f t)^2 ≤ (2*Real.pi*b)^2*2*((spatialD 1 w (P r t))^2+(spatialD Complex.I w (P r t))^2) := by
      have hh := ((hw.differentiable (by decide) (P r t)).hasFDerivAt.comp_hasDerivAt t (dP r t)).deriv
      have h := (fderiv ℝ w (P r t)).le_opNorm (r • ((2*Real.pi) • (unitDirection t*Complex.I)))
      have hu : ‖unitDirection t‖=1 := by simp [unitDirection,norm_circleMap_zero]
      simp only [norm_smul,norm_mul (unitDirection t) Complex.I,Complex.norm_I,hu,mul_one,Real.norm_of_nonneg hrp.le,Real.norm_of_nonneg Real.two_pi_pos.le] at h
      rw [hh,← sq_abs]
      have hp := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
      rw [mul_pow,mul_pow,Real.norm_eq_abs] at hp
      have hbr := (sq_le_sq₀ hrp.le (hrp.le.trans hr.2)).mpr hr.2
      have H := gradient_opNorm_bound w (P r t)
      nlinarith only [hp,mul_le_mul_of_nonneg_right H (mul_nonneg (sq_nonneg r) (sq_nonneg (2*Real.pi))),
        mul_le_mul_of_nonneg_right hbr (mul_nonneg (sq_nonneg (2*Real.pi)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (add_nonneg (sq_nonneg (spatialD 1 w (P r t))) (sq_nonneg (spatialD Complex.I w (P r t))))))]
    have hC : 0 ≤ ringCost b := by dsimp only [ringCost]; positivity
    have hline := (ht'.trans (interval_eval_sq cf ht)).trans
      (intervalIntegral.integral_mono_on zero_le_one (((cf.continuous.pow 2).const_mul 2 |>.add ((cf.continuous_deriv (by decide)).pow 2)).intervalIntegrable ..)
        ((hG r).const_mul (ringCost b) |>.intervalIntegrable ..) (fun s _ => by
          change 2*w (P r s)^2+deriv f s^2 ≤ ringCost b*G (P r s)
          dsimp only [ringCost,G]
          nlinarith [hd s,mul_nonneg (sq_nonneg (2*Real.pi*b)) (sq_nonneg (w (P r s))),sq_nonneg (spatialD 1 w (P r s)),sq_nonneg (spatialD Complex.I w (P r s))]))
    rw [intervalIntegral.integral_const_mul] at hline
    change _ ≤ ringCost b*(∫ t in (0:ℝ)..1,(2*Real.pi*r)*G (P r t))
    rw [intervalIntegral.integral_const_mul]
    nlinarith [mul_le_mul_of_nonneg_left hline (mul_nonneg Real.two_pi_pos.le hrp.le),mul_le_mul_of_nonneg_left hr.1 Real.two_pi_pos.le]
  have C₀ : 0 ≤ ringCost b := by dsimp only [ringCost]; positivity
  have h' := intervalIntegral.integral_mono_on (μ := (volume : Measure ℝ)) hab intervalIntegrable_const
    ((cE.const_mul (ringCost b)).intervalIntegrable ..) lower
  rw [intervalIntegral.integral_const,intervalIntegral.integral_const_mul,smul_eq_mul] at h'
  have he : (∫ r in a..b,E r) ≤ ∫ r in (0:ℝ)..b,E r := intervalIntegral.integral_mono_interval ha.le hab le_rfl (by
    filter_upwards [self_mem_ae_restrict (μ := (volume : Measure ℝ)) measurableSet_Ioc] with r hr
    apply intervalIntegral.integral_nonneg zero_le_one
    intro t _
    exact mul_nonneg (mul_nonneg Real.two_pi_pos.le hr.1.le) (non _)) (cE.intervalIntegrable ..)
  rw [integral_closedDisk_param c (ha.le.trans hab) cg]
  exact (by convert h' using 1; ring : (b-a)*(2*Real.pi*a)/4 ≤ ringCost b*∫ r in a..b,E r) |>.trans (mul_le_mul_of_nonneg_left he C₀)

/-- Circle capacity for arbitrary continuous weak H¹ functions, including
ones that attain the prescribed values at different angular locations at
each radius. -/
theorem circle_hit_energy {w : ℂ → ℝ} {D : ℂ → ℂ} (hw : WeakSpatialGradient w D) (cw : Continuous w)
    (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hit : ∀ r ∈ Icc a b, ∃ z ∈ sphere c r, 1 ≤ |w z|) :
    (b-a)*(2*Real.pi*a)/4 ≤ ringCost b * ((∫ z in closedBall c b,w z^2)+diskEnergy D c b) := by
  let K := closedBall c b
  let hK := isCompact_closedBall c b
  let μ := (volume : Measure ℂ).restrict K
  let u := smoothed w
  have su (n) : ContDiff ℝ ∞ (u n) := smoothed_smooth cw.locallyIntegrable n
  have hun := Metric.tendstoUniformlyOn_iff.mp
    (tendstoLocallyUniformly_iff_forall_isCompact.mp (smoothed_locallyUniformly cw) K hK) (1/2) (by norm_num)
  have he (f g h : ℂ → ℝ) (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hh : MemLp h 2 μ) :
      (∫ z in K,f z^2+g z^2+h z^2) = (∫ z in K,f z^2)+(∫ z in K,g z^2)+(∫ z in K,h z^2) := by
    have H := integral_add (hf.integrable_sq.add hg.integrable_sq) hh.integrable_sq
    simpa only [Pi.add_apply,integral_add hf.integrable_sq hg.integrable_sq,μ] using H
  have ham {f : ℂ → ℝ} (hf : ∀ K : Set ℂ, IsCompact K → MemLp f 2 (volume.restrict K)) :
      Tendsto (fun n => ∫ z in K,(smoothed f n z)^2) atTop (𝓝 (∫ z in K,f z^2)) := by
    have H := mollifier_SquareLimit hf hK
    exact local_square_norm_tendsto H.seq_mem H.lim_mem H.tendsto
  have hD (A : ℂ →L[ℝ] ℝ) (K) (hK : IsCompact K) : MemLp (fun z => A (D z)) 2 (volume.restrict K) :=
    (hw.1 K hK).2.continuousLinearMap_comp A
  have H := (((ham (fun K hK => (hw.1 K hK).1)).add (ham (hD Complex.reCLM))).add (ham (hD Complex.imCLM))).const_mul (ringCost b)
  have hsum : diskEnergy D c b = (∫ z in K,(D z).re^2)+(∫ z in K,(D z).im^2) :=
    integral_add (hD Complex.reCLM K hK).integrable_sq (hD Complex.imCLM K hK).integrable_sq
  rw [hsum,← add_assoc]
  apply ge_of_tendsto H
  filter_upwards [hun] with n hn
  have app (r) (hr : r ∈ Icc a b) : ∃ z ∈ sphere c r, (1/2:ℝ) ≤ |u n z| := by
    obtain ⟨z,hz,hval⟩ := hit r hr
    refine ⟨z,hz,?_⟩
    have h₀ := hn z (closedBall_subset_closedBall hr.2 (sphere_subset_closedBall hz))
    have hnorm := norm_le_norm_add_const_of_dist_le h₀.le
    change |w z| ≤ |u n z|+1/2 at hnorm
    linarith
  have hh := smooth_ring_cost ((su n).of_le (by decide)) c ha hab app
  have m (e : ℂ) : MemLp (spatialD e (u n)) 2 μ :=
    compact_memLp_of_continuous ((su n |>.continuous_fderiv (by simp)).clm_apply continuous_const) hK
  rw [he _ _ _ (compact_memLp_of_continuous (su n).continuous hK) (m 1) (m Complex.I)] at hh
  have heq := hw.mollified_partials n
  change spatialD 1 (u n) = _ ∧ spatialD Complex.I (u n) = _ at heq
  rw [heq.1,heq.2] at hh
  exact hh

end Muskat.Two
