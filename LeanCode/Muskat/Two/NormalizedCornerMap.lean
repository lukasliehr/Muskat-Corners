module

public import Muskat.Two.CoordinateAmplitude
public import Muskat.Two.ScaleTransmission

@[expose] public section

/-! Exact normalization and compact convergence of the corner-scale hydraulic coordinate. -/

noncomputable section

open Set Metric Filter Function Real
open scoped Topology

namespace Muskat.Two

def normalizedCornerMap (Φ : ℂ → ℂ) (c : ℂ) (r : ℝ) (w : ℂ) :=
  (coordinateAmplitude Φ c r)⁻¹ • (Φ (zoom c r w) - Φ c)

theorem normalizedCornerMap_continuous {Φ : ℂ → ℂ} (hΦ : Continuous Φ) (c : ℂ) (r : ℝ) :
    Continuous (normalizedCornerMap Φ c r) := by unfold normalizedCornerMap zoom; fun_prop

@[simp] theorem normalizedCornerMap_zero (Φ : ℂ → ℂ) (c : ℂ) (r : ℝ) : normalizedCornerMap Φ c r 0=0 := by
  simp [normalizedCornerMap,zoom]

theorem coordinateAmplitude_smul {Φ : ℂ → ℂ} (hc : Continuous Φ) (k : ℝ) (c : ℂ) (r : ℝ) :
    coordinateAmplitude (fun w => k • Φ w) c r = |k| *coordinateAmplitude Φ c r := by
  have hc' : Continuous (fun w => k • Φ w) := (continuous_const (y := k)).smul hc
  obtain ⟨w,hw,H⟩ := coordinateAmplitude_attained hc' c r
  obtain ⟨v,hv,G⟩ := coordinateAmplitude_attained hc c r
  have he (z : ℂ) : ‖k • Φ z-k • Φ c‖ = |k| *‖Φ z-Φ c‖ := by rw [←smul_sub,norm_smul,Real.norm_eq_abs]
  apply le_antisymm
  · rw [←H]; exact (he w).trans_le (mul_le_mul_of_nonneg_left (coordinateAmplitude_bound hc hw) (abs_nonneg _))
  · rw [←G,←he v]; exact coordinateAmplitude_bound hc' hv

theorem coordinateAmplitude_zoom {Φ : ℂ → ℂ} (hc : Continuous Φ) (c : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    coordinateAmplitude (fun w => Φ (zoom c r w)-Φ c) 0 s = coordinateAmplitude Φ c (r*s) := by
  let f (z : ℂ) := Φ (zoom c r z)-Φ c
  have cf : Continuous f := by unfold f zoom; fun_prop
  have h0 : f 0 = 0 := by simp [f,zoom]
  obtain ⟨w,hw,heq⟩ := coordinateAmplitude_attained cf 0 s
  obtain ⟨v,hv,heq'⟩ := coordinateAmplitude_attained hc c (r*s)
  rw [h0,sub_zero] at heq
  rw [max_eq_left hs,mem_closedBall_zero_iff] at hw
  rw [max_eq_left (mul_nonneg hr.le hs),mem_closedBall_iff_norm] at hv
  apply le_antisymm
  · rw [←heq]
    apply coordinateAmplitude_bound hc
    rw [max_eq_left (mul_nonneg hr.le hs),mem_closedBall_iff_norm,zoom,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    exact mul_le_mul_of_nonneg_left hw hr.le
  · let z := r⁻¹ • (v-c)
    have hz : z ∈ closedBall (0:ℂ) (max s 0) := by
      rw [mem_closedBall_zero_iff,max_eq_left hs,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hr),inv_mul_eq_div,div_le_iff₀ hr]
      exact hv.trans_eq (mul_comm ..)
    have H := coordinateAmplitude_bound cf hz
    change ‖f z-f 0‖ ≤ coordinateAmplitude f 0 s at H
    rw [h0,sub_zero] at H
    have he : zoom c r z=v := by simp [z,zoom,smul_smul,hr.ne']
    rw [←heq']; simpa [f,he] using H

theorem normalizedCornerMap_amplitude {Φ : ℂ → ℂ} (hc : Continuous Φ) (c : ℂ) {r s : ℝ}
    (hr : 0 < r) (hs : 0 ≤ s) :
    coordinateAmplitude (normalizedCornerMap Φ c r) 0 s =
      coordinateAmplitude Φ c (r*s)/coordinateAmplitude Φ c r := by
  let f := fun w => Φ (zoom c r w)-Φ c
  have cf : Continuous f := by unfold f zoom; fun_prop
  change coordinateAmplitude (fun w => (coordinateAmplitude Φ c r)⁻¹ • f w) 0 s = _
  rw [coordinateAmplitude_smul cf,coordinateAmplitude_zoom hc c hr hs,
    abs_of_nonneg (inv_nonneg.mpr (coordinateAmplitude_nonneg hc c r)),inv_mul_eq_div]

/-- Locally uniform convergence controls the disk maximum at each fixed radius. -/
theorem coordinateAmplitude_tendsto {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ} {G : ℂ → ℂ}
    (hc : ∀ i, Continuous (F i)) (hG : Continuous G) (h : TendstoLocallyUniformly F G l) (c : ℂ) (r : ℝ) :
    Tendsto (fun i => coordinateAmplitude (F i) c r) l (𝓝 (coordinateAmplitude G c r)) := by
  let K := closedBall c (max r 0)
  have hcK : c ∈ K := mem_closedBall_self (le_max_right ..)
  have H := tendstoLocallyUniformly_iff_forall_isCompact.mp h K (isCompact_closedBall _ _)
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp H (ε/3) (by positivity)] with i hi
  obtain ⟨w,hw,hm⟩ := coordinateAmplitude_attained (hc i) c r
  obtain ⟨z,hz,hz'⟩ := coordinateAmplitude_attained hG c r
  rw [←hm,←hz',Real.dist_eq,abs_lt]
  have hw' := coordinateAmplitude_bound hG hw
  have hz'' := coordinateAmplitude_bound (hc i) hz
  rw [←hz'] at hw'
  rw [←hm] at hz''
  have h₁ := dist_triangle4 (G z) (F i z) (F i c) (G c)
  have h₂ := dist_triangle4 (F i w) (G w) (G c) (F i c)
  rw [dist_comm (F i c) (G c)] at h₁
  rw [dist_comm (F i w) (G w)] at h₂
  rw [←dist_eq_norm,←dist_eq_norm] at hw' hz'' ⊢
  constructor <;> linarith [hi c hcK,hi w hw,hi z hz]

theorem normalizedCornerMap_value_zoom {Φ : ℂ → ℂ} (c : ℂ) {r s : ℝ} (h : coordinateAmplitude Φ c r ≠ 0) (v : ℂ) :
    Φ (zoom c (r*s) v)-Φ c = coordinateAmplitude Φ c r • normalizedCornerMap Φ c r (s • v) := by
  rw [normalizedCornerMap,smul_inv_smul₀ h,zoom,zoom,mul_smul]

end Muskat.Two
