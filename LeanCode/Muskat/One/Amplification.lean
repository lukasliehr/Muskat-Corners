module

public import Muskat.One.Increments

@[expose] public section

/-! # Time dependence of pressure accumulation and the load factor -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

theorem accumulation_mono_pressure {p q : ℂ → ℝ} (c : ℂ) (R : ℝ)
    (hpq : ∀ r > 0, p (sample c r) ≤ q (sample c r)) :
    accumulation p c R ≤ accumulation q c R := by
  apply setLIntegral_mono' measurableSet_Ioo
  intro r hr
  exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hpq r hr.1) (pow_nonneg hr.1.le 3))

theorem accumulation_mono_time (S : OneFluid) (c : ℂ) (R : ℝ) :
    MonotoneOn (fun t => accumulation (S.p t) c R) (Ici 0) :=
  fun _ hs _ _ hst => accumulation_mono_pressure c R fun r _ =>
    pressure_mono S hs hst (sample c r)

/-- Monotonicity of the zero-extended pressure orders all adjacent secant slopes
of its time integral. -/
theorem potential_convex (S : OneFluid) (X : ℂ) :
    ConvexOn ℝ (Ici 0) (fun t => potential S.p t X) := by
  apply convexOn_of_slope_mono_adjacent (convex_Ici 0)
  intro x y z hx _ hxy hyz
  have hy : 0 ≤ y := le_trans hx hxy.le
  have hz : 0 ≤ z := hy.trans hyz.le
  rw [← witness_eq_potential S hx X, ← witness_eq_potential S hy X, ← witness_eq_potential S hz X]
  apply le_trans (b := S.p y X)
  · apply (div_le_iff₀ (sub_pos.mpr hxy)).mpr
    simpa [mul_comm] using (pressure_increment_bounds S hx hxy X).2
  · apply (le_div_iff₀ (sub_pos.mpr hyz)).mpr
    simpa [mul_comm] using (pressure_increment_bounds S hy hyz X).1

theorem loadFactor_mono (S : OneFluid) (F : ℂ → ℂ) : MonotoneOn (loadFactor S F) (Ici 0) := by
  intro s hs t _ hst
  apply iSup_mono
  intro y
  apply iSup_mono
  intro hy
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hy.le
  rw [← witness_eq_potential S hs, ← witness_eq_potential S (hs.trans hst)]
  exact witness_mono S hs hst _

theorem ray_load_le (S : OneFluid) (F : ℂ → ℂ) (t : ℝ) {y : ℝ} (hy : 0 < y) :
    ENNReal.ofReal (potential S.p t (pressureRay F y) / y) ≤ loadFactor S F t :=
  le_iSup_of_le y (le_iSup_of_le hy le_rfl)

theorem loadFactor_convex_of_finite (S : OneFluid) (F : ℂ → ℂ) {J : Set ℝ}
    (hJ : Convex ℝ J) (hpos : J ⊆ Ici 0) (hfin : ∀ t ∈ J, loadFactor S F t ≠ ⊤) :
    ConvexOn ℝ J (fun t => (loadFactor S F t).toReal) := by
  refine ⟨hJ, ?_⟩
  intro x hx z hz a b ha hb hab
  let M := a * (loadFactor S F x).toReal + b * (loadFactor S F z).toReal
  have hM : 0 ≤ M := add_nonneg (mul_nonneg ha ENNReal.toReal_nonneg)
    (mul_nonneg hb ENNReal.toReal_nonneg)
  have hratio (t : ℝ) (ht : t ∈ J) (y : ℝ) (hy : 0 < y) :
      potential S.p t (pressureRay F y) / y ≤ (loadFactor S F t).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (hfin t ht)).mp (ray_load_le S F t hy)
  have he : loadFactor S F (a • x + b • z) ≤ ENNReal.ofReal M := by
    refine iSup_le fun y => iSup_le fun hy => ENNReal.ofReal_le_ofReal ?_
    have h := (potential_convex S (pressureRay F y)).2 (hpos hx) (hpos hz) ha hb hab
    dsimp only [smul_eq_mul] at h ⊢
    calc
      _ ≤ (a * potential S.p x (pressureRay F y) + b * potential S.p z (pressureRay F y)) / y :=
        div_le_div_of_nonneg_right h hy.le
      _ = a * (potential S.p x (pressureRay F y)/y) + b * (potential S.p z (pressureRay F y)/y) := by ring
      _ ≤ M := add_le_add (mul_le_mul_of_nonneg_left (hratio x hx y hy) ha)
        (mul_le_mul_of_nonneg_left (hratio z hz y hy) hb)
  simp only [smul_eq_mul] at he ⊢
  change (loadFactor S F (a * x + b * z)).toReal ≤ M
  simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top he

theorem pressureRay_tendsto {S : OneFluid} {x₀ : ℝ} {F : ℂ → ℂ}
    (hF : IsPressureCoordinate S x₀ F) :
    Tendsto (pressureRay F) (𝓝[>] 0) (𝓝 (apex (S.f 0) x₀)) := by
  obtain ⟨_,_,h0,hc,_⟩ := hF
  let d := fun y : ℝ => -(y : ℂ) * Complex.I
  have hd : Continuous d := by dsimp [d]; fun_prop
  have hlim : Tendsto d (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
    simpa [d] using (hd.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have hside : ∀ᶠ y in 𝓝[>] (0:ℝ), d y ∈ {z : ℂ | z.im < 0} := by
    filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with y hy
    simpa [d] using hy
  rw [← h0]
  exact hc.tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hlim,hside⟩)

theorem loadFactor_top_of_released (S : OneFluid) {x₀ t : ℝ}
    (ht : S.releaseTime x₀ < t) {F : ℂ → ℂ} (hF : IsPressureCoordinate S x₀ F) :
    loadFactor S F t = ⊤ := by
  have htpos := (releaseTime_nonneg S x₀).trans_lt ht
  by_contra hfin
  let M := (loadFactor S F t).toReal
  have hb (y : ℝ) (hy : 0 < y) : witness S t (pressureRay F y) ≤ M*y := by
    rw [witness_eq_potential S htpos.le]
    exact (div_le_iff₀ hy).mp ((ENNReal.ofReal_le_iff_le_toReal hfin).mp (ray_load_le S F t hy))
  have hl := (witness_continuous S t).continuousAt.tendsto.comp (pressureRay_tendsto hF)
  have hr : Tendsto (fun y : ℝ => M*y) (𝓝[>] 0) (𝓝 (M*0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have he := le_of_tendsto_of_tendsto hl hr <| Filter.eventually_of_mem self_mem_nhdsWithin
    (fun y hy => hb y hy)
  have hv := (witness_pos_iff S htpos (apex (S.f 0) x₀)).mpr (strict_lift_after_release S ht)
  simpa using hv.not_ge (by simpa using he)

end Muskat.Proof
