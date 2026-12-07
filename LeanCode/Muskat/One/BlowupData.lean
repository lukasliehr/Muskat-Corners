module

public import Muskat.Analysis.Scale
public import Muskat.Analysis.ConformalDomains
public import Muskat.One.Displacement

@[expose] public section

/-! # Scale-invariant graph obstacle data

This form applies to both an actual positive-time slice and a subsequential
blow-up. The two gap bounds distinguish zero limits from positive profiles
without making an identification of positivity on the initial subgraph.
-/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric
open scoped ContDiff Laplacian Topology NNReal

namespace Muskat.Proof

structure GraphObstacle (L : ℝ≥0) where
  initial : ℝ → ℝ
  current : ℝ → ℝ
  u : ℂ → ℝ
  initial_lipschitz : LipschitzWith L initial
  current_lipschitz : LipschitzWith L current
  nested : initial ≤ current
  smooth : ContDiff ℝ 1 u
  nonneg : 0 ≤ u
  poisson : WeakLap univ u ((below current \ below initial).indicator fun _ => 1)
  cone : ∀ (z e : ℂ), L * |e.re| ≤ e.im → u (z+e) ≤ u z
  bounds : ∀ z : ℂ,
    (max 0 (current z.re - max (initial z.re) z.im))^2 / (16*(1+(L:ℝ)^2)) ≤ u z ∧
      u z ≤ 16*(max 0 (current z.re-z.im))^2

/-- Every positive-time slice of a supplied flow determines an obstacle profile. -/
def OneFluid.profile (S : Muskat.OneFluid) {L : ℝ≥0} (hL : LipschitzWith L (S.f 0)) {t : ℝ} (ht : 0 < t) :
    GraphObstacle L where
  initial := S.f 0
  current := S.f t
  u := witness S t
  initial_lipschitz := hL
  current_lipschitz := graph_lipschitz S hL ht.le
  nested := graph_mono S le_rfl ht.le
  smooth := (witness_spec S ht).1
  nonneg := witness_nonneg S t
  poisson := witness_weak S ht.le
  cone := fun z e he => witness_cone_mono S hL ht.le e he z
  bounds := witness_pointwise_gap_bounds S hL ht

theorem rescale_lipschitz {L : ℝ≥0} {g : ℝ → ℝ} (hg : LipschitzWith L g)
    (c : ℂ) {r : ℝ} (hr : 0 < r) : LipschitzWith L (rescaleGraph g c r) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hh := hg.dist_le_mul (c.re+r*x) (c.re+r*y)
  simp only [Real.dist_eq,add_sub_add_left_eq_sub, ← mul_sub, abs_mul,abs_of_pos hr] at hh
  simp only [Real.dist_eq,rescaleGraph,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hr]
  apply (div_le_iff₀ hr).mpr
  linarith

/-- The profile structure is invariant under translation and positive quadratic rescaling. -/
def GraphObstacle.rescale {L : ℝ≥0} (P : GraphObstacle L) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    GraphObstacle L where
  initial := rescaleGraph P.initial c r
  current := rescaleGraph P.current c r
  u := rescaleField P.u c r
  initial_lipschitz := rescale_lipschitz P.initial_lipschitz c hr
  current_lipschitz := rescale_lipschitz P.current_lipschitz c hr
  nested := fun x => div_le_div_of_nonneg_right (sub_le_sub_right (P.nested _) _) hr.le
  smooth := (P.smooth.comp (contDiff_const.add (contDiff_id.const_smul r))).div_const _
  nonneg := fun z => div_nonneg (P.nonneg _) (sq_nonneg _)
  poisson := by
    have H := P.poisson.rescale c hr
    convert H using 1
    funext z
    have e : z ∈ below (rescaleGraph P.current c r) \ below (rescaleGraph P.initial c r) ↔
        scalePoint c r z ∈ below P.current \ below P.initial :=
      and_congr (below_rescaleGraph c hr z) (not_congr (below_rescaleGraph c hr z))
    by_cases hz : scalePoint c r z ∈ below P.current \ below P.initial
    · simp [e.mpr hz,hz]
    · simp only [Function.comp_apply,indicator_of_notMem (e.not.mpr hz),indicator_of_notMem hz]
  cone := by
    intro z e he
    have H := P.cone (scalePoint c r z) (r • e) (by
      simp only [Complex.smul_re,Complex.smul_im,smul_eq_mul,abs_mul,abs_of_pos hr]
      linarith [mul_le_mul_of_nonneg_left he hr.le])
    change P.u (scalePoint c r (z+e))/r^2 ≤ P.u (scalePoint c r z)/r^2
    simp only [scalePoint,smul_add,← add_assoc] at *
    exact div_le_div_of_nonneg_right H (sq_nonneg _)
  bounds := by
    intro z
    let w := scalePoint c r z
    have hre : w.re = c.re+r*z.re := by simp [w,scalePoint]
    have him : w.im = c.im+r*z.im := by simp [w,scalePoint]
    have hy : z.im = (w.im-c.im)/r := by rw [him]; field_simp; ring
    have ha (g : ℝ → ℝ) : rescaleGraph g c r z.re = (g w.re-c.im)/r := by rw [hre]; rfl
    have hsec : rescaleGraph P.current c r z.re - z.im = (P.current w.re - w.im)/r := by rw [ha,hy,← sub_div]; ring
    have hlow : rescaleGraph P.current c r z.re - max (rescaleGraph P.initial c r z.re) z.im =
        (P.current w.re-max (P.initial w.re) w.im)/r := by
      rw [ha,ha,hy,max_div_div_right hr.le,max_sub_sub_right,← sub_div]; ring
    have max_div (a : ℝ) : max 0 (a/r) = max 0 a/r := by simpa using max_div_div_right hr.le 0 a
    rw [hsec,hlow,max_div,max_div,div_pow,div_pow]
    change _ ≤ P.u w/r^2 ∧ P.u w/r^2 ≤ _
    obtain ⟨hl,hu⟩ := P.bounds w
    constructor
    · calc
        _ = ((max 0 (P.current w.re - max (P.initial w.re) w.im))^2/(16*(1+(L:ℝ)^2)))/r^2 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right hl (sq_nonneg r)
    · calc
        _ ≤ (16*(max 0 (P.current w.re-w.im))^2)/r^2 := div_le_div_of_nonneg_right hu (sq_nonneg r)
        _ = _ := by ring

/-- Reconstruction at all spatial points follows from the limiting gap comparisons. -/
theorem GraphObstacle.reconstruction {L : ℝ≥0} (P : GraphObstacle L) :
    below P.current = below P.initial ∪ {z | 0 < P.u z} := by
  ext z
  constructor
  · intro h
    by_cases hz : z ∈ below P.initial
    · exact Or.inl hz
    · right
      have hy : P.initial z.re ≤ z.im := le_of_not_gt hz
      have hd : 0 < P.current z.re-z.im := sub_pos.mpr h
      have hl := (P.bounds z).1
      rw [max_eq_right hy,max_eq_right hd.le] at hl
      exact (div_pos (sq_pos_of_pos hd) (by positivity)).trans_le hl
  · rintro (hin | hp)
    · exact lt_of_lt_of_le hin (P.nested _)
    · by_contra hn
      have hh := (P.bounds z).2
      rw [max_eq_left (sub_nonpos.mpr (le_of_not_gt (show ¬ z.im < P.current z.re from hn)))] at hh
      simp at hh
      exact (show 0 < P.u z from hp).not_ge hh

/-- A nonzero limit is positive everywhere inside its initial cone (or graph).
Together with reconstruction its positivity set is the complete limiting fluid. -/
theorem GraphObstacle.positiveSet_of_ne_zero {L : ℝ≥0} (P : GraphObstacle L) (hP : P.u ≠ 0) :
    {z | 0 < P.u z} = below P.current := by
  obtain ⟨z,hz⟩ : ∃ z, 0 < P.u z := by
    by_contra! h
    exact hP (funext fun z => le_antisymm (h z) (P.nonneg z))
  let D := below P.initial
  let w : ℂ := ⟨z.re,min z.im (P.initial z.re)-1⟩
  have hw : w ∈ D := by change min z.im (P.initial z.re)-1 < _; linarith [min_le_right z.im (P.initial z.re)]
  have hwpos : 0 < P.u w := by
    have H := P.cone w (z-w) (by simp [w])
    exact hz.trans_le (by simpa using H)
  have hD := isOpen_below P.initial_lipschitz.continuous
  have hwk : WeakLap D P.u 0 := by
    intro φ hφ
    rw [(P.poisson.mono (subset_univ D)) φ hφ]
    apply setIntegral_congr_fun hD.measurableSet
    intro y hy
    have hn : y ∉ below P.current \ below P.initial := fun h => h.2 hy
    simp [hn]
  have hneg : WeakSubharmonic D (-P.u) := by
    intro φ hφ _
    have he := hwk φ hφ
    simp only [Pi.zero_apply,zero_mul,integral_zero] at he
    simp [Pi.neg_apply,neg_mul,integral_neg,he]
  have hpos := weak_strong_maximum hD (isSimplyConnected_below P.initial_lipschitz.continuous).isPathConnected.isConnected.isPreconnected
    P.smooth.continuous.neg.continuousOn hneg (fun z _ => neg_nonpos.mpr (P.nonneg z)) ⟨w,hw,neg_neg_of_pos hwpos⟩
  rw [P.reconstruction]
  exact (union_eq_right.mpr (show below P.initial ⊆ {z | 0 < P.u z} from fun z hz => neg_neg_iff_pos.mp (hpos z hz))).symm

end Muskat.Proof
