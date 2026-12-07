module

public import Muskat.Two.PairCompactness
public import Muskat.Two.ScaleTransmission
public import Muskat.Two.BlowdownSelection
public import Muskat.Two.FlatInterface

@[expose] public section

/-! A bounded graph disappears at infinity. Tail-selected dilations give a
nonzero flat-interface limit if a normalized sublinear pair is nonconstant. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof
open scoped Topology ContDiff

namespace Muskat.Two

theorem measurable_phase {g : ℝ → ℝ} (hg : Continuous g) (l h : ℝ) :
    Measurable (phaseValue g l h) :=
  Measurable.ite (isOpen_below hg).measurableSet measurable_const measurable_const

theorem phase_range (g : ℝ → ℝ) (l h : ℝ) (z : ℂ) :
    min l h ≤ phaseValue g l h z ∧ phaseValue g l h z ≤ max l h := by
  unfold phaseValue
  split
  · exact ⟨min_le_left ..,le_max_left ..⟩
  · exact ⟨min_le_right ..,le_max_right ..⟩

theorem phase_zoom_tendsto {g : ℝ → ℝ} {M : ℝ} (hM : ∀ x, |g x| ≤ M)
    {r : ℕ → ℝ} (hr : ∀ n, 0 < r n) (ht : Tendsto r atTop atTop) (l h : ℝ) :
    ∀ᵐ z : ℂ, Tendsto (fun n => phaseValue g l h (zoom 0 (r n) z)) atTop (𝓝 (flatConductivity l h z)) := by
  let f (n : ℕ) (x : ℝ) := g (r n*x)/r n
  have he (n z) : phaseValue g l h (zoom 0 (r n) z) = phaseValue (f n) l h z := by
    unfold phaseValue
    simp only [zoom,zero_add,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_zero]
    simp only [show z.im < f n z.re ↔ r n*z.im < g (r n*z.re) by
      dsimp only [f]; rw [lt_div_iff₀ (hr n),mul_comm]]
  simp only [he]
  apply ae_phaseValue_tendsto (g := fun _ => 0) continuous_const
  intro x
  apply squeeze_zero_norm' _ (by simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp ht).const_mul M)
  filter_upwards with n
  change |g (r n*x)/r n| ≤ _
  rw [abs_div,abs_of_pos (hr n),div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (hM _) (inv_nonneg.mpr (hr n).le)

theorem zoom_cont (c : ℂ) (r : ℝ) : Continuous (zoom c r) :=
  continuous_const.add ((continuous_const (y := r)).smul continuous_id)

theorem zoom_conjugate (c : ℂ → ℝ) (D : ℂ → ℂ) (r N : ℝ) :
    (fun z => (r/N) • conjugateGradient c D (zoom 0 r z)) =
    conjugateGradient (fun z => c (zoom 0 r z)) (fun z => (r/N) • D (zoom 0 r z)) := by
  funext z
  simp only [conjugateGradient,mul_smul_comm,smul_comm (r/N)]

/-- A two-phase conjugate pair with sublinear pointwise growth on an
entire bounded graph is constant, here normalized to zero at the origin. -/
theorem sublinear_pair_zero {g : ℝ → ℝ} (hg : Continuous g) {B : ℝ} (hb : ∀ x, |g x| ≤ B)
    {l h : ℝ} (hl : 0 < l) (hh : 0 < h) {u v : ℂ → ℝ} {D : ℂ → ℂ}
    (hu : Continuous u) (hv : Continuous v) (h0 : u 0 = 0 ∧ v 0 = 0)
    (hU : WeakSpatialGradient u D) (hV : WeakSpatialGradient v (conjugateGradient (phaseValue g l h) D))
    (hC : ConductiveGradient (phaseValue g l h) D)
    (hI : ConductiveGradient (fun z => (phaseValue g l h z)⁻¹) (conjugateGradient (phaseValue g l h) D))
    {a C : ℝ} (ha : 0 ≤ a) (ha' : a < 1) (hC₀ : 0 ≤ C)
    (hpow : ∀ R ≥ 1, ∀ z ∈ closedBall (0:ℂ) R, |u z|+|v z| ≤ C*R^a) :
    ∀ z, u z = 0 ∧ v z = 0 := by
  by_contra! hne
  obtain ⟨z₀,hn⟩ := hne
  have hpos : 0 < |u z₀|+|v z₀| := by
    by_cases hz : u z₀ = 0
    · simpa only [hz,abs_zero,zero_add,abs_pos] using hn hz
    · positivity
  let N := pairAmplitude u v
  have hP : 0 < N ‖z₀‖ := hpos.trans_le (pairAmplitude_bound hu hv (by simp))
  let b := (a+1)/2
  have hab : a < b := by dsimp [b]; linarith
  have hb₀ : 0 ≤ b := ha.trans hab.le
  have hb₁ : b < 1 := by dsimp [b]; linarith
  have hN (R : ℝ) (hR : 1 ≤ R) : N R ≤ C*R^a := by
    obtain ⟨z,hz,he⟩ := pairAmplitude_attained hu hv R
    rw [max_eq_left (zero_le_one.trans hR)] at hz
    exact he.ge.trans (hpow R hR z hz)
  obtain ⟨r,hr,hsc⟩ := select_blowdown_scales (pairAmplitude_mono hu hv) hP hC₀ hab hN
  let μ := phaseValue g l h
  let c (n : ℕ) := fun z => μ (zoom 0 (r n) z)
  let A (n : ℕ) := N (r n)
  let U (n : ℕ) (z : ℂ) := u (zoom 0 (r n) z)/A n
  let V (n : ℕ) (z : ℂ) := v (zoom 0 (r n) z)/A n
  let G (n : ℕ) (z : ℂ) := (r n/A n) • D (zoom 0 (r n) z)
  have hrp (n) : 0 < r n := zero_lt_one.trans_le (hsc n).1
  have hap (n) : 0 < A n := (hsc n).2.1
  have hEq (n z) : |U n z|+|V n z| = (|u (zoom 0 (r n) z)|+|v (zoom 0 (r n) z)|)/A n := by
    simp only [U,V,abs_div,abs_of_pos (hap n),add_div]
  have hloc (n : ℕ) {z : ℂ} {R : ℝ} (hR : 1 ≤ R) (hz : ‖z‖ ≤ R) :
      |U n z|+|V n z| ≤ 2*R^b := by
    rw [hEq,div_le_iff₀ (hap n)]
    apply le_trans _ ((hsc n).2.2 R hR)
    apply pairAmplitude_bound hu hv
    rw [mem_closedBall_zero_iff,max_eq_left (mul_nonneg (zero_le_one.trans hR) (hrp n).le)]
    simp only [zoom,zero_add,norm_smul,Real.norm_eq_abs,abs_of_pos (hrp n)]
    exact (mul_le_mul_of_nonneg_left hz (hrp n).le).trans_eq (mul_comm ..)
  have bound (K : Set ℂ) (hK : IsCompact K) : ∃ T : ℝ, ∀ n z, z ∈ K → |U n z|+|V n z| ≤ T := by
    obtain ⟨R,_,hR⟩ := hK.isBounded.exists_pos_norm_lt
    exact ⟨_,fun n z hz => hloc n (le_max_left 1 R) ((hR z hz).le.trans (le_max_right ..))⟩
  have cU (n) : Continuous (U n) := (hu.comp (zoom_cont 0 (r n))).div_const _
  have cV (n) : Continuous (V n) := (hv.comp (zoom_cont 0 (r n))).div_const _
  have hu' (n) : WeakSpatialGradient (U n) (G n) := by
    simpa only [sub_zero] using hU.zoom_normalize 0 (hrp n) 0 (A n)
  have hv' (n) : WeakSpatialGradient (V n) (conjugateGradient (c n) (G n)) := by
    simpa only [sub_zero,zoom_conjugate] using hV.zoom_normalize 0 (hrp n) 0 (A n)
  have hc' (n) : ConductiveGradient (c n) (G n) := hC.zoom_normalize 0 (hrp n) (A n)
  have hi' (n) : ConductiveGradient (fun z => (c n z)⁻¹) (conjugateGradient (c n) (G n)) := by
    simpa only [zoom_conjugate] using hI.zoom_normalize 0 (hrp n) (A n)
  have flatM : Measurable (flatConductivity l h) := measurable_phase continuous_const l h
  obtain ⟨s,w,q,E,hs,cw,cq,hw,hq,_,hwe,hqe,_⟩ := conjugate_compactness (lt_min hl hh)
    (hl.trans_le (le_max_left ..)) cU cV hu' hv' hc' hi' (fun n => (measurable_phase hg l h).comp (zoom_cont 0 (r n)).measurable)
    flatM (fun n z => phase_range g l h _) (phase_zoom_tendsto hb hrp hr l h) bound
  have htu (z) := (hw.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have htv (z) := (hq.tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ z)
  have he0 : w 0 = 0 ∧ q 0 = 0 := by
    constructor
    · apply tendsto_nhds_unique (htu 0)
      simpa only [Function.comp_apply,U,zoom,smul_zero,add_zero,h0.1,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
    · apply tendsto_nhds_unique (htv 0)
      simpa only [Function.comp_apply,V,zoom,smul_zero,add_zero,h0.2,zero_div] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have vanish := flatPair_sublinear_zero cw cq hl hh hwe hqe he0 hb₁
    (C := 2) (fun z hz => le_of_tendsto ((htu z).abs.add (htv z).abs) (.of_forall fun n => hloc (s n) hz le_rfl))
  let K := closedBall (0:ℂ) 1
  have compactK : IsCompact K := isCompact_closedBall _ _
  have hU₀ := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp hw K compactK) (1/3) (by norm_num)
  have hV₀ := Metric.tendstoUniformlyOn_iff.mp (tendstoLocallyUniformly_iff_forall_isCompact.mp hq K compactK) (1/3) (by norm_num)
  obtain ⟨n,hn,hn'⟩ := (hU₀.and hV₀).exists
  let j := s n
  obtain ⟨x,hx,hxN⟩ := pairAmplitude_attained hu hv (r j)
  rw [max_eq_left (hrp j).le,mem_closedBall_zero_iff] at hx
  let y := (r j)⁻¹ • x
  have hy : y ∈ K := by
    apply mem_closedBall_zero_iff.mpr
    change ‖(r j)⁻¹ • x‖ ≤ 1
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_pos (hrp j),inv_mul_eq_div,div_le_iff₀ (hrp j),one_mul]
    exact hx
  have hzoom : zoom 0 (r j) y = x := by simp [zoom,y,(hrp j).ne']
  have hm := hEq j y
  rw [hzoom,hxN] at hm
  change |U j y|+|V j y| = A j/A j at hm
  rw [div_self (hap j).ne'] at hm
  have h₁ := hn y hy
  have h₂ := hn' y hy
  simp only [Real.dist_eq,(vanish y).1,(vanish y).2,zero_sub,abs_neg,Function.comp_apply] at h₁ h₂
  change |U j y| < 1/3 at h₁
  change |V j y| < 1/3 at h₂
  linarith

end Muskat.Two
