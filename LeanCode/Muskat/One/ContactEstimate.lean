module

public import Muskat.One.Necessity
public import Muskat.One.DetectorLimits

@[expose] public section

/-! # Consequences of the local barrier comparison -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ENNReal NNReal Topology
namespace Muskat.Proof

def rayLoad (S : OneFluid) (F : ℂ → ℂ) (t y : ℝ) := potential S.p t (pressureRay F y)/y

/-- The scale-uniform contact test. The potential at one interior sample
controls the apex and the entire shorter ray. -/
structure ContactEstimate (S : OneFluid) (x₀ : ℝ) (F : ℂ → ℂ) where
  threshold : ℝ
  scale : ℝ
  fraction : ℝ
  factor : ℝ
  threshold_pos : 0 < threshold
  scale_pos : 0 < scale
  fraction_pos : 0 < fraction
  factor_pos : 0 < factor
  contact : ∀ t ≥ 0, ∀ y ∈ Ioc 0 scale,
    let I := scaleIntegral F (apex (S.f 0) x₀) (2*y)
    I < ⊤ → rayLoad S F t y * I.toReal ≤ threshold →
    witness S t (apex (S.f 0) x₀) = 0 ∧
      ∀ z ∈ Ioc 0 (fraction*y), rayLoad S F t z ≤ factor*rayLoad S F t y

theorem ContactEstimate.finite {S : OneFluid} {x₀ : ℝ} {F : ℂ → ℂ}
    (E : ContactEstimate S x₀ F) (hF : IsPressureCoordinate S x₀ F) {t y : ℝ} (ht : 0 ≤ t)
    (hy : y ∈ Ioc 0 E.scale) (hI : scaleIntegral F (apex (S.f 0) x₀) (2*y) < ⊤)
    (hload : rayLoad S F t y * (scaleIntegral F (apex (S.f 0) x₀) (2*y)).toReal ≤ E.threshold) :
    loadFactor S F t < ⊤ := by
  let z := E.fraction*y
  have hz : 0 < z := mul_pos E.fraction_pos hy.1
  have H := (E.contact t ht y hy hI hload).2
  apply lt_of_le_of_lt (b := ENNReal.ofReal (E.factor*rayLoad S F t y)) _ ENNReal.ofReal_lt_top
  refine iSup_le fun v => iSup_le fun hv => ENNReal.ofReal_le_ofReal ?_
  rcases le_total v z with h | h
  · exact H v ⟨hv,h⟩
  · exact (rayRatio_antitone S ht hF hz hv h).trans (H z ⟨hz,le_rfl⟩)

theorem ContactEstimate.wait_of_finite {S : OneFluid} {x₀ mL mR R : ℝ}
    (C : CornerChart (S.f 0) x₀) (hC : IsPressureCoordinate S x₀ C.F)
    (E : ContactEstimate S x₀ C.F) (hs : InitialSides (S.f 0) x₀ mL mR) (hR : 0 < R)
    (hp : accumulation (S.p 0) (apex (S.f 0) x₀) R < ⊤) : 0 < S.releaseTime x₀ := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨A,hA⟩ := S.bounded
  let y := E.scale
  have hy : 0 < y := E.scale_pos
  have hI := (C.accumulation_iff_scaleIntegral (S.pressure 0 le_rfl) hC.2.2.2.2 hL hA hs hR
    (show 0 < 2*y by positivity)).mp hp
  let I := (scaleIntegral C.F (apex (S.f 0) x₀) (2*y)).toReal
  let X := pressureRay C.F y
  have hi : IntervalIntegrable (fun t => S.p t X) volume 0 1 :=
    MonotoneOn.intervalIntegrable (by
      rw [uIcc_of_le zero_le_one]
      exact fun _ hx _ _ hxy => pressure_mono S hx.1 hxy X)
  have htend := ((tail_primitive_continuous zero_lt_one hi).div_const y).mul_const I
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), rayLoad S C.F t y*I < E.threshold := by
    simpa [rayLoad,potential,X] using htend.eventually_lt_const
      (show 0/y*I < E.threshold by simpa using E.threshold_pos)
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hl⟩ := (pos.and small).exists
  have H := (E.contact t (le_of_lt (show 0<t from ht)) y ⟨hy,le_rfl⟩ hI hl.le).1
  have rel := release_interval S (le_of_lt (show 0<t from ht)) (x := x₀)
  exact lt_of_lt_of_le ht (rel.1.mpr (rel.2.mpr H))

theorem ContactEstimate.terminal_lower {S : OneFluid} {x₀ : ℝ} {F : ℂ → ℂ} (E : ContactEstimate S x₀ F)
    (hT : 0 < S.releaseTime x₀) {y : ℝ} (hy : y ∈ Ioc 0 E.scale)
    (hI : scaleIntegral F (apex (S.f 0) x₀) (2*y) < ⊤) :
    E.threshold ≤ rayLoad S F (S.releaseTime x₀) y*(scaleIntegral F (apex (S.f 0) x₀) (2*y)).toReal := by
  let T := S.releaseTime x₀
  let I := (scaleIntegral F (apex (S.f 0) x₀) (2*y)).toReal
  have H : ContinuousAt (fun t => rayLoad S F t y * I) T :=
    ((continuousAt_potential_time S (pressureRay F y) hT).div_const y).mul_const I
  apply ge_of_tendsto (H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi T)))
  filter_upwards [self_mem_nhdsWithin (a := T) (s := Ioi T)] with t ht
  apply le_of_not_gt
  intro hbad
  have ht' : T < t := ht
  have htpos := hT.trans ht'
  have hc := (E.contact t htpos.le y hy hI hbad.le).1
  exact ht'.not_ge ((release_interval S htpos.le).1.mpr ((release_interval S htpos.le).2.mpr hc))

end Muskat.Proof
