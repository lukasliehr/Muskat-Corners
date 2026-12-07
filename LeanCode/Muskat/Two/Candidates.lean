module

public import Muskat.Two.Basic
public import Muskat.Two.Darcy

@[expose] public section

/-! Compact, separated classes of approximate corners on a fixed scale. -/

set_option autoImplicit false

noncomputable section

open Set Filter
open scoped Topology

namespace Muskat.Two

/-- Two fits at distinct centers less than 2ρ/3 apart force the slope jump at
the left center to be at most ten times the tolerance. The three samples of
the centered second difference all lie on the left flank of the right center. -/
theorem flankFits_separation {g : ℝ → ℝ} {x y L ε ρ p q p' q' : ℝ}
    (hx : FlankFits g x L ε ρ p q) (hy : FlankFits g y L ε ρ p' q')
    (hxy : x < y) (hd : y - x ≤ 2 * ρ / 3) : |q - p| ≤ 10 * ε := by
  let r := (y-x)/2
  have hr : 0 < r := by dsimp [r]; linarith
  have h3 : 3*r ≤ ρ := by dsimp [r]; linarith
  have hEq : y = x + 2*r := by dsimp [r]; ring
  have a := abs_le.mp (hx.2.2 r ⟨hr,by linarith⟩).1
  have b := abs_le.mp (hx.2.2 r ⟨hr,by linarith⟩).2
  have c := abs_le.mp (hy.2.2 r ⟨hr,by linarith⟩).1
  have d := abs_le.mp (hy.2.2 (2*r) ⟨by linarith,by linarith⟩).1
  have e := abs_le.mp (hy.2.2 (3*r) ⟨by linarith,h3⟩).1
  rw [show y-r = x+r by linarith] at c
  rw [show y-2*r = x by linarith] at d
  rw [show y-3*r = x-r by linarith] at e
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]
  · apply (mul_le_mul_iff_left₀ hr).mp
    linarith only [a.1,a.2,b.1,b.2,c.1,c.2,d.1,d.2,e.1,e.2]

/-- At fixed radius and tolerance impose a closed lower bound on the magnitude
of the slope jump. -/
def candidateSet {T : Type*} (f : T → ℝ → ℝ) (L ε ρ δ : ℝ) : Set (T × ℝ) :=
  {z | ∃ p q, FlankFits (f z.1) z.2 L ε ρ p q ∧ δ ≤ |q - p|}

theorem isClosed_candidateSet {T : Type*} [TopologicalSpace T] {f : T → ℝ → ℝ}
    (hf : Continuous (Function.uncurry f)) (L ε ρ δ : ℝ) :
    IsClosed (candidateSet f L ε ρ δ) := by
  let B := Icc (-L) L
  let P := (T × ℝ) × (B × B)
  let F : P → ℝ := fun w => f w.1.1 w.1.2
  let A : Set P := {w | δ ≤ |(w.2.2 : ℝ) - w.2.1| ∧ ∀ r ∈ Ioc 0 ρ,
    |F w - f w.1.1 (w.1.2-r) - (w.2.1 : ℝ)*r| ≤ ε*r ∧
    |f w.1.1 (w.1.2+r) - F w - (w.2.2 : ℝ)*r| ≤ ε*r}
  have hF : Continuous F := hf.comp continuous_fst
  have hleft (r : ℝ) : Continuous (fun w : P => f w.1.1 (w.1.2-r)) :=
    hf.comp (by fun_prop : Continuous (fun w : P => (w.1.1,w.1.2-r)))
  have hright (r : ℝ) : Continuous (fun w : P => f w.1.1 (w.1.2+r)) :=
    hf.comp (by fun_prop : Continuous (fun w : P => (w.1.1,w.1.2+r)))
  have hA : IsClosed A := by
    simp only [A, setOf_and, setOf_forall]
    apply IsClosed.inter
    · apply isClosed_le continuous_const
      fun_prop
    · refine isClosed_iInter fun r => isClosed_iInter fun _ => ?_
      apply IsClosed.inter <;> apply isClosed_le _ continuous_const <;> fun_prop
  have heq : Prod.fst '' A = candidateSet f L ε ρ δ := by
    ext z
    constructor
    · rintro ⟨⟨z,⟨p,q⟩⟩,hz,rfl⟩
      exact ⟨p,q,⟨abs_le.mpr p.2,abs_le.mpr q.2,hz.2⟩,hz.1⟩
    · rintro ⟨p,q,hfit,hgap⟩
      exact ⟨⟨z,⟨⟨p,abs_le.mp hfit.1⟩,⟨q,abs_le.mp hfit.2.1⟩⟩⟩,⟨hgap,hfit.2.2⟩,rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace A hA

/-- Restricting a candidate class to a compact time set and a sufficiently
short compact spatial interval gives a compact set with unique centers. -/
theorem candidateWindow {I : Set ℝ} (S : TwoFluid I) {L ε ρ δ l u : ℝ}
    (hgap : 10*ε < δ) (hw : u-l ≤ 2*ρ/3) {J : Set I} (hJ : IsCompact J) :
    let K := (J ×ˢ Icc l u) ∩ candidateSet (fun t : I => S.f t) L ε ρ δ
    IsCompact K ∧ InjOn Prod.fst K := by
  refine ⟨(hJ.prod isCompact_Icc).inter_right
    (isClosed_candidateSet (continuousHeight S) ..), ?_⟩
  rintro ⟨t,x⟩ ⟨⟨_,hx⟩,p,q,hfit,hδ⟩ ⟨s,y⟩ ⟨⟨_,hy⟩,p',q',hfit',hδ'⟩ heq
  change t = s at heq
  subst s
  apply congrArg (Prod.mk t)
  rcases lt_trichotomy x y with hlt | h | hgt
  · have hs := flankFits_separation hfit hfit' hlt (by linarith [hx.1,hy.2])
    linarith
  · exact h
  · have hs := flankFits_separation hfit' hfit hgt (by linarith [hy.1,hx.2])
    linarith

/-- All true spacetime corners are covered by countably many compact classes
with unique centers. Their projections can still contain intervals at this
stage. The proof chooses slope accuracy before the spatial radius. -/
theorem cornerCover {a b : ℝ} (S : TwoFluid (Icc a b)) :
    ∃ K : ℕ × ℕ × ℤ → Set (Icc a b × ℝ),
      (∀ i, IsCompact (K i) ∧ InjOn Prod.fst (K i)) ∧
      {z : Icc a b × ℝ | IsCorner (S.f z.1) z.2} ⊆ ⋃ i, K i := by
  obtain ⟨L, hL⟩ := S.lipschitz
  let scale (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hpos (n : ℕ) : 0 < scale n := by dsimp [scale]; positivity
  let K (i : ℕ × ℕ × ℤ) : Set (Icc a b × ℝ) :=
    (univ ×ˢ Icc ((i.2.2 : ℝ)*(scale i.2.1/4)) ((i.2.2+1 : ℝ)*(scale i.2.1/4))) ∩
      candidateSet (fun t : Icc a b => S.f t) L (scale i.1/16) (scale i.2.1) (scale i.1)
  refine ⟨K, ?_, ?_⟩
  · rintro ⟨n,m,j⟩
    exact candidateWindow S (by linarith [hpos n]) (by nlinarith [hpos m]) isCompact_univ
  · rintro ⟨t,x⟩ hcorner
    obtain ⟨p,q,hpq,hfit⟩ := approxCorner (hL _ t.2) hcorner
    obtain ⟨n,hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hpq.symm))
    obtain ⟨ρ,hρ,hfit⟩ := hfit (scale n/16) (by linarith [hpos n])
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt hρ
    let d := scale m/4
    have hd : 0 < d := by dsimp [d]; linarith [hpos m]
    let j := ⌊x / d⌋
    have hl : (j : ℝ)*d ≤ x := (le_div_iff₀ hd).mp (Int.floor_le _)
    have hu : x < ((j : ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
    exact mem_iUnion.mpr ⟨⟨n,m,j⟩, ⟨⟨mem_univ _,hl,hu.le⟩,
      p,q,hfit.mono le_rfl hm.le,hn.le⟩⟩

/-- At every individual time, including each endpoint, the set of horizontal
locations of finite-secant corners is countable. -/
theorem countableCornerSlice {a b : ℝ} (S : TwoFluid (Icc a b)) (t : Icc a b) :
    {x : ℝ | IsCorner (S.f t) x}.Countable := by
  obtain ⟨K,hK,hcover⟩ := cornerCover S
  let A (i : ℕ × ℕ × ℤ) := {x : ℝ | (t,x) ∈ K i}
  have ha (i) : (A i).Subsingleton := by
    intro x hx y hy
    exact congrArg Prod.snd ((hK i).2 hx hy rfl)
  apply (countable_iUnion fun i => (ha i).countable).mono
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover (show (t,x) ∈ _ from hx))
  exact mem_iUnion.mpr ⟨i,hi⟩

end Muskat.Two
