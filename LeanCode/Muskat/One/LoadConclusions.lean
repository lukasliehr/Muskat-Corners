module

public import Muskat.One.AccumulationLimit
public import Muskat.One.SmallSecants

@[expose] public section

/-! # The pressure conclusions obtained from the scale-uniform contact test -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem ContactEstimate.terminal_load_top {S : OneFluid} {x₀ mL mR : ℝ} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) (E : ContactEstimate S x₀ C.F)
    (hs : InitialSides (S.f 0) x₀ mL mR) (hT : 0 < S.releaseTime x₀) :
    loadFactor S C.F (S.releaseTime x₀) = ⊤ := by
  let T := S.releaseTime x₀
  let c := apex (S.f 0) x₀
  obtain ⟨B,hB,Y,hY,H⟩ := uniform_contact_product C hC hs hT (witness_zero_at_release S _)
  have tail := inverseRadius_tail C (show 0<2*Y by linarith) (H Y ⟨hY,le_rfl⟩).1
  have hd : Tendsto (fun y : ℝ => 2*y) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hcont : ContinuousAt (fun y : ℝ => 2*y) 0 := by fun_prop
      simpa only [mul_zero] using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy using mul_pos (by norm_num : (0:ℝ)<2) hy
  by_contra hf
  let M := (loadFactor S C.F T).toReal
  have hp := (tail.comp hd).const_mul M
  have ht := le_of_tendsto_of_tendsto tendsto_const_nhds hp (by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hY),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds E.scale_pos)] with y hy hyY hys
    have H₁ := E.terminal_lower hT ⟨hy,le_of_lt (show y<E.scale from hys)⟩ (H y ⟨hy,le_of_lt (show y<Y from hyY)⟩).1
    exact H₁.trans (mul_le_mul_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal hf).mp (ray_load_le S C.F T hy))
      ENNReal.toReal_nonneg))
  exact E.threshold_pos.not_ge (by simpa only [mul_zero] using ht)

theorem loadFactor_eq_of_coordinates {S : OneFluid} {x₀ : ℝ} {F G : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) (hG : IsPressureCoordinate S x₀ G) :
    loadFactor S F = loadFactor S G := by
  funext t
  apply iSup_congr
  intro y
  apply iSup_congr
  intro hy
  have he : pressureRay F y = pressureRay G y := pressureCoordinate_unique hF hG (x := -(y:ℂ)*Complex.I) (by simpa)
  rw [he]

theorem pressure_amplification_of_contact_estimate (S : OneFluid) {x₀ mL mR : ℝ}
    (hsides : InitialSides (S.f 0) x₀ mL mR) (hcorner : mL ≠ mR)
    (hwait : 0 < S.releaseTime x₀) {F : ℂ → ℂ} (hF : IsPressureCoordinate S x₀ F)
    (C : CornerChart (S.f 0) x₀) (hC : IsPressureCoordinate S x₀ C.F) (E : ContactEstimate S x₀ C.F) :
    let T := S.releaseTime x₀
    let c := apex (S.f 0) x₀
    let A := sample c
    let v := potential S.p
    let p₀ := S.p 0
    let Λ := loadFactor S F
    let P := fun t => accumulation (S.p t) c
    ∃ C > 0, ∃ r₁ > 0,
      -- (1) The load factor up to and at release.
      (∀ t ∈ Ico 0 T, Λ t < ⊤) ∧ (∀ t ≥ T, Λ t = ⊤) ∧
      ConvexOn ℝ (Ico 0 T) (fun t => (Λ t).toReal) ∧ MonotoneOn Λ (Ico 0 T) ∧
      Tendsto Λ (𝓝[<] T) (𝓝 ⊤) ∧
      -- (2) Bounds for integrated and instantaneous pressure at Aᵣ.
      (∀ t ∈ Ioo 0 T, ∀ r ∈ Ioc 0 r₁,
        t * p₀ (A r) ≤ v t (A r) ∧ v t (A r) ≤ C * (Λ t).toReal * p₀ (A r)) ∧
      (∀ t ∈ Ioo 0 T, ∀ s ∈ Ico 0 t, ∀ r ∈ Ioc 0 r₁,
        p₀ (A r) ≤ S.p s (A r) ∧ S.p s (A r) ≤ C * (Λ t).toReal / (t - s) * p₀ (A r)) ∧
      -- (3) The current pressure accumulation.
      (∀ R > 0, MonotoneOn (fun t => P t R) (Ici 0)) ∧
      (∀ t ∈ Ico 0 T, P 0 r₁ ≤ P t r₁ ∧ P t r₁ < ⊤) ∧
      P T r₁ = ⊤ ∧ Tendsto (fun t => P t r₁) (𝓝[<] T) (𝓝 ⊤) := by
  intro T c A v p₀ Λ P
  have hΛ : Λ = loadFactor S C.F := loadFactor_eq_of_coordinates hF hC
  have hfinite (t : ℝ) (ht : t ∈ Ico 0 T) : Λ t < ⊤ := hΛ.symm ▸ E.preterminal_finite C hC hsides hwait t ht
  have htop : Λ T = ⊤ := hΛ.symm ▸ E.terminal_load_top C hC hsides hwait
  have hmon := loadFactor_mono S F
  obtain ⟨B,hB,R,hR,HR⟩ := sample_amplification S hsides hF
  have hf₀ := contactNecessary S hsides hwait hR (witness_zero_at_release S _)
  have hlim := accumulation_left_top S hwait c R (E.terminal_potential_accumulation C hC hsides hwait hR)
  refine ⟨B,hB,R,hR,hfinite,?_,?_,hmon.mono (fun _ hx => hx.1),?_,?_,?_,?_,?_,hlim⟩
  · intro t ht
    rcases ht.eq_or_lt with he | he
    · exact he ▸ htop
    · exact loadFactor_top_of_released S he hF
  · exact loadFactor_convex_of_finite S F (convex_Ico _ _) (fun _ hx => hx.1) (fun t ht => (hfinite t ht).ne)
  · have H := loadFactor_left_limit S F hwait
    change Tendsto Λ (𝓝[<] T) (𝓝 (Λ T)) at H
    simpa only [htop] using H
  · intro t ht r hr
    exact (HR ht.1 (hfinite t ⟨ht.1.le,ht.2⟩).ne r hr).1
  · intro t ht s hst r hr
    exact (HR ht.1 (hfinite t ⟨ht.1.le,ht.2⟩).ne r hr).2 s hst
  · intro r hr
    exact accumulation_mono_time S c r
  · intro s hs
    refine ⟨accumulation_mono_time S c R (show (0:ℝ) ∈ Ici 0 by simp) hs.1 hs.1,?_⟩
    obtain ⟨t,hst,htT⟩ := exists_between hs.2
    have ht := hs.1.trans_lt hst
    let M := B*(Λ t).toReal/(t-s)
    have hM : 0 ≤ M := div_nonneg (mul_nonneg hB.le ENNReal.toReal_nonneg) (sub_nonneg.mpr hst.le)
    have upper : P s R ≤ ENNReal.ofReal M * P 0 R := by
      change accumulation (S.p s) c R ≤ ENNReal.ofReal M * accumulation (S.p 0) c R
      unfold accumulation
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      have hh := ((HR ht (hfinite t ⟨ht.le,htT⟩).ne r ⟨hr.1,hr.2.le⟩).2 s ⟨hs.1,hst⟩).2
      rw [← ENNReal.ofReal_mul hM]
      exact ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right hh (pow_nonneg hr.1.le 3)).trans_eq (by ring))
    exact upper.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf₀)

end Muskat.Proof
