module

public import Muskat.One.ConeChords
public import Muskat.One.ReleasedGraph

@[expose] public section

/-! # Classification of nonzero homogeneous cone profiles -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

theorem complexGradient_top {L : ℝ≥0} (P : GraphObstacle L) (x : ℝ) :
    complexGradient P.u (apex P.current x) = 0 := by
  let c := apex P.current x
  have h := (P.bounds c).2
  have hz : P.u c = 0 := le_antisymm (by simpa [c,apex] using h) (P.nonneg _)
  have hm : IsLocalMin P.u c := Eventually.of_forall (fun z => hz ▸ P.nonneg z)
  change complexGradient P.u c = 0
  simp [complexGradient,hm.fderiv_eq_zero]

theorem phase_match {L : ℝ≥0} (P : GraphObstacle L) (hom : HomogeneousQuadratic P.u)
    {A : ℂ} (hA : EqOn (complexGradient P.u) (fun z => A*z) (closure (below P.initial)))
    {e s n : ℝ} (he : e ≠ 0) (hs : ∀ x, 0 < e*x → P.initial x = s*x)
    (hn : ∀ x, 0 < e*x → P.current x = n*x) : A = slopeParameter s - slopeParameter n := by
  let z (m : ℝ) : ℂ := ⟨e,m*e⟩
  have hnz : 0 < e*e := mul_self_pos.mpr he
  have hzs : z s ∈ closure (below P.initial) := by
    rw [closure_below P.initial_lipschitz.continuous]
    change s*e ≤ P.initial e
    rw [hs _ hnz]
  have hG₁ := hA hzs
  change complexGradient P.u (z s) = A*(z s) at hG₁
  have hG₂ : complexGradient P.u (z n) = 0 := by
    have H := complexGradient_top P e
    simpa [apex,hn _ hnz,z] using H
  have zf (m : ℝ) : z m = (1+(m : ℂ)*Complex.I)* (e : ℂ) := by
    apply Complex.ext <;> simp [z,Complex.mul_re,Complex.mul_im]
  have hc : (e : ℂ) ≠ 0 := by exact_mod_cast he
  have hec (m : ℝ) : (1+(m : ℂ)*Complex.I) ≠ 0 := by
    intro H; have J := congrArg Complex.re H; norm_num [Complex.mul_re] at J
  have hsn := P.nested e
  rw [hs _ hnz, hn _ hnz] at hsn
  rcases hsn.lt_or_eq with hsn | hsn
  · let W := {w : ℂ | 0 < e*w.re ∧ s*w.re < w.im ∧ w.im < n*w.re}
    have hW : IsOpen W := (isOpen_lt continuous_const (continuous_const.mul Complex.continuous_re)).inter
      ((isOpen_lt (continuous_const.mul Complex.continuous_re) Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im (continuous_const.mul Complex.continuous_re)))
    have hcv : Convex ℝ W := by
      let W' := ((e • Complex.reLm) ⁻¹' Ioi 0) ∩
        ((Complex.imLm - s • Complex.reLm) ⁻¹' Ioi 0) ∩ ((n • Complex.reLm-Complex.imLm) ⁻¹' Ioi 0)
      have eq : W = W' := by
        apply Set.ext; intro w
        change _ ↔ ((0 < e*w.re ∧ 0 < w.im-s*w.re) ∧ 0 < n*w.re-w.im)
        simp [W,and_assoc]
      rw [eq]
      exact (((convex_Ioi (0 : ℝ)).linear_preimage (e • Complex.reLm)).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage (Complex.imLm - s • Complex.reLm))).inter
        ((convex_Ioi (0 : ℝ)).linear_preimage (n • Complex.reLm-Complex.imLm))
    have hweak : WeakLap W P.u (fun _ => 1) := by
      intro φ hφ
      rw [(P.poisson.mono (subset_univ W)) φ hφ]
      apply setIntegral_congr_fun hW.measurableSet
      intro w hw
      have hm : w ∈ below P.current \ below P.initial := by
        refine ⟨?_,?_⟩
        · change w.im < P.current w.re; rw [hn _ hw.1]; exact hw.2.2
        · change ¬ w.im < P.initial w.re; rw [hs _ hw.1]; exact not_lt.mpr hw.2.1.le
      simp [hm]
    have hedges : ∀ v ∈ Icc (s*e) (n*e), (⟨e,v⟩ : ℂ) ∈ closure W := by
      intro v hv
      have hI : v ∈ closure (Ioo (s*e) (n*e)) := by rw [closure_Ioo hsn.ne]; exact hv
      have hi : vertical e '' Ioo (s*e) (n*e) ⊆ W := by rintro _ ⟨y,hy,rfl⟩; exact ⟨hnz,hy⟩
      exact closure_mono hi (mem_closure_image (vertical_deriv e v).continuousAt hI)
    obtain ⟨B,hB⟩ := homogeneous_gradient_on_phase P.smooth hom hW hcv.isPreconnected
      (by simp [W]) 1 hweak
    have hleft := hB (z s) (hedges _ ⟨le_rfl,hsn.le⟩)
    have hright := hB (z n) (hedges _ ⟨hsn.le,le_rfl⟩)
    rw [hG₁] at hleft
    rw [hG₂] at hright
    change A * z s = B*z s + ((1*e : ℝ) : ℂ) at hleft
    change (0 : ℂ) = B*z n + ((1*e : ℝ) : ℂ) at hright
    rw [one_mul,zf] at hleft hright
    have H₁ : A*(1+(s:ℂ)*Complex.I) = B*(1+(s:ℂ)*Complex.I)+1 := by
      apply mul_right_cancel₀ hc; linear_combination hleft
    have H₂ : B*(1+(n:ℂ)*Complex.I) = -1 := by
      apply mul_right_cancel₀ hc; linear_combination -hright
    have heq : A-B = slopeParameter s := by
      rw [slopeParameter,← one_div]; apply (eq_div_iff (hec s)).2; linear_combination H₁
    have heq' : B = -slopeParameter n := by
      rw [slopeParameter,← one_div,← neg_div]; apply (eq_div_iff (hec n)).2; exact H₂
    rw [heq'] at heq
    linear_combination heq
  · have eq := mul_right_cancel₀ he hsn
    subst n
    rw [hG₂,zf] at hG₁
    have hn0 := mul_ne_zero (hec s) hc
    simp only [sub_self]
    exact (mul_eq_zero.mp hG₁.symm).resolve_right hn0

/-- The nonzero homogeneous profile with a genuine initial corner has exactly
the two swapped negative reciprocal slopes. -/
theorem cone_slopes {L : ℝ≥0} (P : GraphObstacle L) (hom : HomogeneousQuadratic P.u) (hu : P.u ≠ 0)
    {s t : ℝ} (hst : s ≠ t) (hinit : P.initial = tangentGraph s t) (hfree : P.current 0 = 0) :
    P.current = tangentGraph (-1/t) (-1/s) := by
  let l := -P.current (-1)
  let r := P.current 1
  have hcur : P.current = tangentGraph l r := homogeneous_current_tangent P hu hom hfree
  let D := below P.initial
  have hD : IsOpen D := isOpen_below P.initial_lipschitz.continuous
  have w0 : WeakLap D P.u (fun _ => 0) := by
    intro φ hφ
    rw [(P.poisson.mono (subset_univ D)) φ hφ]
    apply setIntegral_congr_fun hD.measurableSet
    intro z hz
    have hn : z ∉ below P.current \ below P.initial := fun h => h.2 hz
    simp [hn]
  have hs0 : P.initial 0 = 0 := by simp [hinit,tangentGraph]
  have hcon := (isSimplyConnected_below P.initial_lipschitz.continuous).isPathConnected.isConnected.isPreconnected
  obtain ⟨A,hA⟩ := homogeneous_gradient_on_phase P.smooth hom hD hcon (by simp [D,below,hs0]) 0 w0
  have hAe : EqOn (complexGradient P.u) (fun z => A*z) (closure D) := fun z hz => by simpa using hA z hz
  have hneq : A ≠ 0 := by
    intro hh
    let z := -Complex.I
    have hz : z ∈ D := by simp [z,D,below,hs0]
    have hp : 0 < P.u z := (Set.ext_iff.mp (P.positiveSet_of_ne_zero hu) z).mpr
      (lt_of_lt_of_le (show z.im < P.initial z.re from hz) (P.nested _))
    have HG := hAe (subset_closure hz)
    have hi := congrArg Complex.im HG
    simp [complexGradient,hh,Complex.mul_im,z] at hi
    have H := homogeneous_euler P.smooth hom z
    simp only [z,map_neg] at H
    change 0 < P.u (-Complex.I) at hp
    linarith
  have ha := phase_match P hom hAe (e := -1) (s := s) (n := l) (by norm_num)
    (fun x hx => by rw [hinit]; simp [tangentGraph,(show x ≤ 0 by linarith)])
    (fun x hx => by rw [hcur]; simp [tangentGraph,(show x ≤ 0 by linarith)])
  have hb := phase_match P hom hAe (e := 1) (s := t) (n := r) (by norm_num)
    (fun x hx => by rw [hinit]; simp [tangentGraph,(show ¬x ≤ 0 by linarith)])
    (fun x hx => by rw [hcur]; simp [tangentGraph,(show ¬x ≤ 0 by linarith)])
  have hsl : s ≠ l := fun he => hneq (by simpa [he] using ha)
  obtain ⟨hl,hr⟩ := matched_slope_chords hst hsl (ha.symm.trans hb)
  have ht : t ≠ 0 := fun h => by simp [h] at hl
  have hs : s ≠ 0 := fun h => by simp [h] at hr
  exact hcur.trans (by rw [(eq_div_iff ht).mpr hl,(eq_div_iff hs).mpr hr])

/-- Exact source equality plus exterior vanishing uniquely determines the field
of a global profile. The harmonic difference vanishes on an open set. -/
theorem GraphObstacle.field_unique {L : ℝ≥0} (P Q : GraphObstacle L)
    (hi : P.initial = Q.initial) (hc : P.current = Q.current) : P.u = Q.u := by
  have hw := P.poisson
  rw [hi,hc] at hw
  have hA := (isOpen_below Q.current_lipschitz.continuous).measurableSet.diff (isOpen_below Q.initial_lipschitz.continuous).measurableSet
  have hloc := (continuous_const (y := (1:ℝ))).locallyIntegrable (μ := volume) |>.indicator hA
  have hzero : WeakLap univ (P.u-Q.u) 0 := by
    simpa using hw.sub Q.poisson P.smooth.continuous.locallyIntegrable Q.smooth.continuous.locallyIntegrable hloc hloc
  have hf := harmonic_of_weakLap_zero isOpen_univ (P.smooth.continuous.sub Q.smooth.continuous).continuousOn hzero
  have hA : AnalyticOnNhd ℝ (P.u-Q.u) univ := fun z hz => HarmonicAt.analyticAt (hf z hz)
  let U := {z : ℂ | Q.current z.re < z.im}
  have hU : IsOpen U := isOpen_lt (Q.current_lipschitz.continuous.comp Complex.continuous_re) Complex.continuous_im
  let c : ℂ := ⟨0,Q.current 0+1⟩
  have he : P.u - Q.u =ᶠ[𝓝 c] 0 := by
    filter_upwards [hU.mem_nhds (show c ∈ U from lt_add_one (Q.current 0))] with z hz
    have H := (P.bounds z).2
    rw [hc,max_eq_left (sub_nonpos.mpr (le_of_lt (show Q.current z.re < z.im from hz)))] at H
    have J := (Q.bounds z).2
    rw [max_eq_left (sub_nonpos.mpr (le_of_lt (show Q.current z.re < z.im from hz)))] at J
    change P.u z-Q.u z = 0
    exact sub_eq_zero.mpr ((le_antisymm (by simpa using H) (show 0 ≤ P.u z from P.nonneg z)).trans
      (le_antisymm (by simpa using J) (show 0 ≤ Q.u z from Q.nonneg z)).symm)
  exact sub_eq_zero.mp (hA.eq_of_eventuallyEq analyticOnNhd_const he)

/-- A nonzero homogeneous profile with a genuine initial corner is unique. -/
theorem homogeneous_cone_unique {L : ℝ≥0} (P Q : GraphObstacle L) (hp : HomogeneousQuadratic P.u)
    (hq : HomogeneousQuadratic Q.u) (hpn : P.u ≠ 0) (hqn : Q.u ≠ 0) {s t : ℝ} (hst : s ≠ t)
    (hi : P.initial = tangentGraph s t) (hj : Q.initial = tangentGraph s t)
    (hpf : P.current 0 = 0) (hqf : Q.current 0 = 0) : P.u = Q.u ∧ P.current = Q.current := by
  have he := (cone_slopes P hp hpn hst hi hpf).trans (cone_slopes Q hq hqn hst hj hqf).symm
  exact ⟨P.field_unique Q (hi.trans hj.symm) he,he⟩

/-- With a flat initial half-plane the only homogeneous contact profile is zero.
Both matching conditions have the same initial line parameter, so the two new
slopes coincide; nesting then forces the old and new lines to coincide. -/
theorem flat_homogeneous_zero {L : ℝ≥0} (P : GraphObstacle L) (hom : HomogeneousQuadratic P.u)
    {s : ℝ} (hinit : P.initial = fun x => s*x) (hfree : P.current 0 = 0) : P.u = 0 := by
  by_contra hu
  let l := -P.current (-1)
  let r := P.current 1
  have hcur : P.current = tangentGraph l r := homogeneous_current_tangent P hu hom hfree
  let D := below P.initial
  have hD : IsOpen D := isOpen_below P.initial_lipschitz.continuous
  have w0 : WeakLap D P.u (fun _ => 0) := by
    intro φ hφ
    rw [(P.poisson.mono (subset_univ D)) φ hφ]
    apply setIntegral_congr_fun hD.measurableSet
    intro z hz
    have hn : z ∉ below P.current \ below P.initial := fun h => h.2 hz
    simp [hn]
  have hcon := (isSimplyConnected_below P.initial_lipschitz.continuous).isPathConnected.isConnected.isPreconnected
  obtain ⟨A,hA⟩ := homogeneous_gradient_on_phase P.smooth hom hD hcon (by simp [D,below,hinit]) 0 w0
  have hAe : EqOn (complexGradient P.u) (fun z => A*z) (closure D) := fun z hz => by simpa using hA z hz
  have ha := phase_match P hom hAe (e := -1) (s := s) (n := l) (by norm_num)
    (fun x _ => by rw [hinit]) (fun x hx => by rw [hcur]; simp [tangentGraph,(show x ≤ 0 by linarith)])
  have hb := phase_match P hom hAe (e := 1) (s := s) (n := r) (by norm_num)
    (fun x _ => by rw [hinit]) (fun x hx => by rw [hcur]; simp [tangentGraph,(show ¬x ≤ 0 by linarith)])
  have hlr := sub_right_inj.mp (ha.symm.trans hb)
  have he : l = r := by
    unfold slopeParameter at hlr
    have hf := inv_injective hlr
    simpa [Complex.mul_im] using congrArg Complex.im hf
  have hl := P.nested (-1)
  have hr := P.nested 1
  rw [hinit,hcur] at hl hr
  simp [tangentGraph,he] at hl hr
  have heq : r = s := le_antisymm hl hr
  have hi : P.initial = P.current := by rw [hinit,hcur,he,heq]; funext z; simp [tangentGraph]
  have hall := P.poisson
  rw [hi] at hall
  have hw : WeakLap univ P.u 0 := by simpa [Pi.zero_def] using hall
  have H := harmonic_of_weakLap_zero isOpen_univ P.smooth.continuous.continuousOn hw
  have har : AnalyticOnNhd ℝ P.u univ := fun z hz => HarmonicAt.analyticAt (H z hz)
  apply hu (har.eq_of_eventuallyEq analyticOnNhd_const (z₀ := Complex.I) ?_)
  have O := isOpen_lt (P.current_lipschitz.continuous.comp Complex.continuous_re) Complex.continuous_im
  filter_upwards [O.mem_nhds (show P.current Complex.I.re < Complex.I.im by simp [hfree])] with z hz
  apply le_antisymm _ (P.nonneg z)
  have he := (P.bounds z).2
  simpa [max_eq_left (sub_nonpos.mpr (le_of_lt (show P.current z.re < z.im from hz)))] using he

end Muskat.Proof
