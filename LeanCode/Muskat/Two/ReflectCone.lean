module

public import Muskat.Two.ReflectGradient
public import Muskat.Two.CornerLimit
public import Muskat.Two.AngularWedgeModes
public import Muskat.Two.ModeScale

@[expose] public section

/-! Reflection of both the physical and hydraulic planes reduces an
upward cone to a downward cone. The two conjugations preserve the winding
and the right-ray stream values of the homogeneous profiles. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace Complex
open scoped Topology ContDiff ComplexConjugate

namespace Muskat.Two

def reflectMap (W : ℂ → ℂ) (z : ℂ) := conj (W (conj z))

theorem reflectMap_cont {W : ℂ → ℂ} (h : Continuous W) : Continuous (reflectMap W) :=
  Complex.continuous_conj.comp (h.comp Complex.continuous_conj)

theorem loop_reflect (r : ℝ) (s : unitInterval) :
    conj (circleMap 0 r (2*Real.pi*(s:ℝ)-Real.pi)) = circleMap 0 r (2*Real.pi*(unitInterval.symm s:ℝ)-Real.pi) := by
  simp only [circleMap,zero_add,map_mul,Complex.conj_ofReal,← Complex.exp_conj,Complex.conj_I,show (unitInterval.symm s:ℝ)=1-(s:ℝ) from rfl]
  congr 2
  push_cast
  ring

theorem winding_reflect {W : ℂ → ℂ} (cW : Continuous W) (hn : ∀ z ≠ 0, W z ≠ 0) {R : ℝ} (hR : 0 < R) :
    windingNumber (diskBoundaryCurve (reflectMap W) (reflectMap_cont cW) 0 R) 0 =
      windingNumber (diskBoundaryCurve W cW 0 R) 0 := by
  let γ := diskBoundaryCurve W cW 0 R
  let δ := diskBoundaryCurve (reflectMap W) (reflectMap_cont cW) 0 R
  have he (t : unitInterval) : δ t = conj (γ (unitInterval.symm t)) :=
    congrArg (fun z => conj (W z)) (loop_reflect R t)
  have hc : γ 0 = γ 1 := by
    change W (circleMap 0 R (2*Real.pi*(0:ℝ)-Real.pi)) = W (circleMap 0 R (2*Real.pi*(1:ℝ)-Real.pi))
    congr 1
    have hh := (periodic_circleMap (0:ℂ) R) (-Real.pi)
    rw [show -Real.pi+2*Real.pi=Real.pi by ring] at hh
    simpa only [mul_zero,zero_sub,mul_one,show 2*Real.pi-Real.pi=Real.pi by ring] using hh.symm
  have hne (t : unitInterval) : γ t ≠ 0 := hn _ ((norm_pos_iff.mp (by simpa only [norm_circleMap_zero,abs_of_pos hR]
    using hR : 0 < ‖circleMap 0 R (2*Real.pi*(t:ℝ)-Real.pi)‖)))
  obtain ⟨L,hL⟩ := exists_isLogLiftOf (shiftedCurve γ 0) (fun s => by simpa [shiftedCurve] using hne s)
  let M : C(unitInterval,ℂ) := ⟨fun s => conj (L (unitInterval.symm s)),Complex.continuous_conj.comp (L.continuous.comp unitInterval.continuous_symm)⟩
  have hM : IsLogLiftOf M (shiftedCurve δ 0) := by
    intro s
    change Complex.exp (conj (L (unitInterval.symm s))) = δ s-0
    rw [Complex.exp_conj,hL,he]; simp [shiftedCurve]
  have hw := windingNumber_spec (γ := γ) (q := 0) hc hne hL
  have hδ := windingNumber_spec (γ := δ) (q := 0) (by rw [he,he,unitInterval.symm_zero,unitInterval.symm_one,hc])
    (fun s => by rw [he]; exact (map_ne_zero _).mpr (hne _)) hM
  change conj (L (unitInterval.symm 1))-conj (L (unitInterval.symm 0)) = _ at hδ
  rw [unitInterval.symm_one,unitInterval.symm_zero] at hδ
  have hh := congrArg Complex.im hw
  have ht := congrArg Complex.im hδ
  simp [Complex.mul_im,Complex.mul_re] at hh ht
  have hEq : (windingNumber δ 0 : ℝ) = (windingNumber γ 0 : ℝ) := by
    apply (mul_left_cancel₀ (a := 2*Real.pi) (by positivity))
    linarith
  exact_mod_cast hEq

theorem conj_real_smul (s : ℝ) (z : ℂ) : conj (s • z) = s • conj z := by simp [Complex.real_smul]

def CornerModePair.reflected {q : ℝ} (P : CornerModePair (⟨1,-q⟩ : ℂ)) : CornerModePair (⟨1,q⟩ : ℂ) where
  lowDegree := P.lowDegree
  highDegree := P.highDegree
  low_pos := P.low_pos
  low_lt_one := P.low_lt_one
  one_lt_high := P.one_lt_high
  high_lt_two := P.high_lt_two
  low := reflectMap P.low
  high := reflectMap P.high
  low_cont := reflectMap_cont P.low_cont
  high_cont := reflectMap_cont P.high_cont
  low_scale := fun s hs z => by simp only [reflectMap,conj_real_smul,P.low_scale s hs]
  high_scale := fun s hs z => by simp only [reflectMap,conj_real_smul,P.high_scale s hs]
  low_ray := P.low_ray
  high_ray := P.high_ray

theorem CornerModePair.mix_reflected {q : ℝ} (P : CornerModePair (⟨1,-q⟩ : ℂ)) (a b : ℝ) :
    reflectMap (P.mix a b) = P.reflected.mix a b := by
  funext z; simp [CornerModePair.mix,reflectMap,CornerModePair.reflected,Complex.real_smul]

theorem wedge_neg (p q : ℝ) : -wedge p q = wedge (-p) (-q) := by
  funext x; by_cases hx : x < 0 <;> simp [wedge,hx]

theorem cone_outer_power {p q l h : ℝ} {W : ℂ → ℂ} (T : IsConeTangent p q l h W) :
    ∃ C N : ℝ, ∀ z, 1 ≤ ‖z‖ → ‖W z‖ ≤ C*‖z‖^N := by
  obtain ⟨C,n,H⟩ := T.polynomial
  exact ⟨C,n,fun z hz => by simpa only [Real.rpow_natCast] using H z hz⟩

theorem downward_two_mode {p q l h : ℝ} (hpq : q < p) (hl : 0 < l) (hh : 0 < h) (hme : l ≠ h)
    {W : ℂ → ℂ} (T : IsConeTangent p q l h W) :
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ W = (wedgeModePair hpq hl hh hme).mix a b := by
  obtain ⟨D,hU,hV⟩ := T.gradient
  exact wedge_two_mode_coordinate hpq hl hh hme (Complex.continuous_re.comp T.continuous)
    (Complex.continuous_im.comp T.continuous) hU hV T.zero T.nonzero (cone_outer_power T) T.winding

theorem upward_two_mode {p q l h : ℝ} (hpq : p < q) (hl : 0 < l) (hh : 0 < h) (hme : l ≠ h)
    {W : ℂ → ℂ} (T : IsConeTangent p q l h W) :
    let P := wedgeModePair (neg_lt_neg hpq) hh hl hme.symm
    ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ W = P.reflected.mix a b := by
  let P := wedgeModePair (neg_lt_neg hpq) hh hl hme.symm
  let V := reflectMap W
  let cv := reflectMap_cont T.continuous
  obtain ⟨D,hU,hV⟩ := T.gradient
  obtain ⟨hU',hV'⟩ := reflected_conjugate (wedge_continuous p q) l h hU hV
  rw [wedge_neg] at hV'
  have hn (z : ℂ) (hz : z ≠ 0) : V z ≠ 0 := (map_ne_zero _).mpr (T.nonzero _ ((map_ne_zero _).mpr hz))
  have hg : ∃ C N : ℝ, ∀ z, 1 ≤ ‖z‖ → ‖V z‖ ≤ C*‖z‖^N := by
    obtain ⟨C,N,h⟩ := cone_outer_power T
    exact ⟨C,N,fun z hz => by simpa only [V,reflectMap,Complex.norm_conj] using h (conj z) (by simpa only [Complex.norm_conj] using hz)⟩
  have h₀ : V 0 = 0 := by simp [V,reflectMap,T.zero]
  have hw : ∀ R > 0,windingNumber (diskBoundaryCurve V cv 0 R) 0 = 1 := fun R hR => (winding_reflect T.continuous T.nonzero hR).trans (T.winding R hR)
  obtain ⟨a,b,hnz,H⟩ := wedge_two_mode_coordinate (neg_lt_neg hpq) hh hl hme.symm (Complex.continuous_re.comp cv) (Complex.continuous_im.comp cv)
    (u := fun z => (V z).re) (v := fun z => (V z).im) hU' hV' h₀ hn hg hw
  change V = P.mix a b at H
  refine ⟨a,b,hnz,?_⟩
  rw [← P.mix_reflected,← H]
  funext z; simp [V,reflectMap]

/-- Every literal corner, in either orientation, has one fixed pair of
homogeneous modes which contains all subsequential normalized tangents. -/
theorem cornerMixedLimits {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) {t : I} {x p q : ℝ}
    (hpq : p ≠ q) (hleft : Tendsto (fun r => (S.f t x-S.f t (x-r))/r) (𝓝[>] 0) (𝓝 p))
    (hright : Tendsto (fun r => (S.f t (x+r)-S.f t x)/r) (𝓝[>] 0) (𝓝 q)) :
    ∃ P : CornerModePair (⟨1,q⟩ : ℂ), P.MixedLimits (hydraulicCoordinate S hμ t) (apex (S.f t) x) := by
  have proof (P : CornerModePair (⟨1,q⟩ : ℂ)) (mix : ∀ W, IsConeTangent p q S.μLower S.μUpper W →
      ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ W=P.mix a b) :
      P.MixedLimits (hydraulicCoordinate S hμ t) (apex (S.f t) x) := by
    intro r hr hr0
    obtain ⟨s,W,hs,hT,h⟩ := hydraulicCornerLimit hμ hleft hright hr (hr0.mono_right nhdsWithin_le_nhds)
    obtain ⟨a,b,hne,he⟩ := mix W hT
    exact ⟨s,hs,a,b,hne,he ▸ h⟩
  rcases lt_or_gt_of_ne hpq with h|h
  · exact ⟨_,proof _ (fun _ T => upward_two_mode h S.viscosities.1 S.viscosities.2 hμ T)⟩
  · exact ⟨_,proof _ (fun _ T => downward_two_mode h S.viscosities.1 S.viscosities.2 hμ T)⟩

end Muskat.Two
