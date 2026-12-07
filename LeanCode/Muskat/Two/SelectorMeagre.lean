module

public import Muskat.Two.SelectorProfile

@[expose] public section

/-! Compact candidate windows and meagerness of times possessing a selected corner mode. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

def selectorWindow (m : ℕ) (j : ℤ) := Icc ((j:ℝ)*(selectorGrid m/4)) (((j:ℝ)+1)*(selectorGrid m/4))

def selectorPiece {a b : ℝ} (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper)
    (L : ℝ≥0) (n₀ n m : ℕ) (j : ℤ) (sign : Bool) : Set (Icc a b × ℝ) :=
  let T := dissipationLevel S (n₀:ℝ)
  let W (t : T) := auxiliaryTrace S hμ t.1
  let M (t : T) := cornerAmplitude S hμ t.1
  (fun z : T × ℝ => (z.1.1,z.2)) '' (((univ ×ˢ selectorWindow m j) ∩
    candidateSet (fun t : T => S.f t.1) L (selectorAccuracy L n) (selectorGrid m) (selectorGrid n)) ∩
    {z | SelectorBounds (W z.1) (M z.1 z.2) z.2 (selectorAperture L)
      (selectorGrid n) (selectorGrid n) (2-selectorGrid n) (selectorGrid m) sign})

theorem selectorPiece_mem {a b : ℝ} {S : TwoFluid (Icc a b)} {hμ : S.μLower ≠ S.μUpper}
    {L : ℝ≥0} {n₀ n m : ℕ} {j : ℤ} {sign : Bool} (z : Icc a b × ℝ) :
    z ∈ selectorPiece S hμ L n₀ n m j sign ↔ z.1 ∈ dissipationLevel S n₀ ∧ z.2 ∈ selectorWindow m j ∧
      z ∈ candidateSet (fun t : Icc a b => S.f t) L (selectorAccuracy L n) (selectorGrid m) (selectorGrid n) ∧
      SelectorBounds (auxiliaryTrace S hμ z.1) (cornerAmplitude S hμ z.1 z.2) z.2 (selectorAperture L)
        (selectorGrid n) (selectorGrid n) (2-selectorGrid n) (selectorGrid m) sign := by
  constructor
  · rintro ⟨⟨t,x⟩,⟨⟨⟨_,hx⟩,hf⟩,hB⟩,rfl⟩
    exact ⟨t.property,hx,hf,hB⟩
  · rintro ⟨hT,hx,hf,hB⟩
    exact ⟨(⟨z.1,hT⟩,z.2),⟨⟨⟨mem_univ _,hx⟩,hf⟩,hB⟩,rfl⟩

theorem selectorPiece_compact {a b : ℝ} (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper)
    (L : ℝ≥0) (n₀ n m : ℕ) (j : ℤ) (sign : Bool) :
    IsCompact (selectorPiece S hμ L n₀ n m j sign) ∧ InjOn Prod.fst (selectorPiece S hμ L n₀ n m j sign) := by
  let T := dissipationLevel S (n₀:ℝ)
  letI : CompactSpace T := isCompact_iff_compactSpace.mp (isClosed_dissipationLevel S hμ n₀).isCompact
  let J := selectorWindow m j
  have hW : Continuous (fun z : T × ℝ => auxiliaryTrace S hμ z.1.1 z.2) := auxiliaryTrace_continuousOnLevel S hμ n₀
  have hM := amplitude_continuous_section S hμ n₀
  have hF : Continuous (fun z : T × ℝ => S.f z.1.1 z.2) :=
    (continuousHeight S).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have hc := isClosed_selectorBounds (W := fun t : T => auxiliaryTrace S hμ t.1)
    (M := fun t : T => cornerAmplitude S hμ t.1) hW hM (selectorAperture L)
    (selectorGrid n) (selectorGrid n) (2-selectorGrid n) (selectorGrid m) sign
  constructor
  · exact (((isCompact_univ.prod isCompact_Icc).inter_right
      (isClosed_candidateSet (f := fun t : T => S.f t.1) hF ..)).inter_right hc).image
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · have inj := (candidateWindow S (L := L) (ρ := selectorGrid m) (selectorAccuracy_spec L n).2.1
      (l := (j:ℝ)*(selectorGrid m/4)) (u := ((j:ℝ)+1)*(selectorGrid m/4))
      (by nlinarith [selectorGrid_pos m]) (J := univ) isCompact_univ).2
    intro z hz w hw hzw
    exact inj ⟨⟨mem_univ _,((selectorPiece_mem z).mp hz).2.1⟩,((selectorPiece_mem z).mp hz).2.2.1⟩
      ⟨⟨mem_univ _,((selectorPiece_mem w).mp hw).2.1⟩,((selectorPiece_mem w).mp hw).2.2.1⟩ hzw

set_option maxHeartbeats 1000000 in
theorem selectorPiece_nowhereDense {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper)
    (L : ℝ≥0) (n₀ n m : ℕ) (j : ℤ) (sign : Bool) :
    IsNowhereDense (Prod.fst '' selectorPiece S hμ L n₀ n m j sign) := by
  let K := selectorPiece S hμ L n₀ n m j sign
  obtain ⟨hK,hI⟩ := selectorPiece_compact S hμ L n₀ n m j sign
  obtain ⟨_,⟨sel,hselc,hSel⟩,hN⟩ := compactSelector hab hK hI
  apply hN
  intro l u hlu hinc
  let J := Icc (l:ℝ) (u:ℝ)
  have hJ : J ⊆ Icc a b := Icc_subset_Icc l.property.1 u.property.2
  have hluR : (l:ℝ) < (u:ℝ) := hlu
  let proj := projIcc (l:ℝ) (u:ℝ) hluR.le
  let i (t : ℝ) : Icc a b := ⟨proj t,hJ (proj t).property⟩
  have hi : Continuous i := (continuous_subtype_val.comp (continuous_projIcc (h := hluR.le))).subtype_mk _
  let p (t : ℝ) : Prod.fst '' K := ⟨i t,hinc (show l ≤ i t ∧ i t ≤ u from (proj t).property)⟩
  have hpc : Continuous p := hi.subtype_mk _
  let ξ := sel ∘ p
  have hξ : Continuous ξ := hselc.comp hpc
  have mem (t : ℝ) := (selectorPiece_mem (i t,ξ t)).mp (hSel (p t))
  let T := dissipationLevel S (n₀:ℝ)
  let lev (t : ℝ) : T := ⟨i t,(mem t).1⟩
  have hlev : Continuous lev := hi.subtype_mk _
  have hj {t : ℝ} (ht : t ∈ J) : (i t : ℝ) = t := by simp [i,proj,projIcc_of_mem hluR.le ht]
  have hP (t : ℝ) (ht : t ∈ J) : (⟨t,hJ ht⟩ : Icc a b) ∈ T := by
    have hu : i t = ⟨t,hJ ht⟩ := Subtype.ext (hj ht)
    exact hu ▸ (mem t).1
  let M (t r : ℝ) := cornerAmplitude S hμ (i t) (ξ t) r
  have hM (r : ℝ) : Continuous (fun t => M t r) := (amplitude_continuous_section S hμ n₀ r).comp (hlev.prodMk hξ)
  have H := selectorAccuracy_spec L n
  apply no_selector_interval hab.le hlu S hμ hJ hP hξ.continuousOn (fun r _ => (hM r).continuousOn)
    H.1 (selectorGrid_pos m) (selectorGrid_pos n) (selectorGrid_pos n) (selectorGrid_pos n)
    (k := 2-selectorGrid n) (by linarith [selectorGrid_pos n]) (selectorAperture_range L).1 (selectorAperture_range L).2 H.2.2
  · intro t ht
    have h := (mem t).2.2.1
    change ∃ p q, FlankFits (S.f (i t)) (ξ t) L _ _ p q ∧ _ ≤ |q-p| at h
    rwa [hj ht] at h
  · intro t ht
    have h := (mem t).2.2.2
    change SelectorBounds (auxiliaryTrace S hμ (i t)) (M t) (ξ t) _ _ _ _ _ sign at h
    rwa [hj ht] at h

/-- Countably many compact, nowhere-dense time projections cover every corner
with a selected non-affine auxiliary trace profile. -/
theorem selected_corner_times_meagre {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b))
    (hμ : S.μLower ≠ S.μUpper) :
    IsMeagre (Prod.fst '' {z : Icc a b × ℝ | IsCorner (S.f z.1) z.2 ∧ SelectedTraceProfile S hμ z.1 z.2}) := by
  obtain ⟨L,hL⟩ := S.lipschitz
  let J := ℕ × ℕ × ℕ × ℤ × Bool
  let K (i : J) := selectorPiece S hμ L i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2
  have hh : IsMeagre (⋃ i : J, Prod.fst '' K i) := isMeagre_iUnion (fun i =>
    (selectorPiece_nowhereDense hab S hμ L i.1 i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2).isMeagre)
  apply hh.mono
  rintro t ⟨⟨u,x⟩,⟨hc,hs⟩,rfl⟩
  obtain ⟨n,m,b₀,hf,hB⟩ := profile_in_flux_class S hμ u x hc hs (hL _ u.property)
  obtain ⟨n₀,hn₀⟩ : ∃ n₀ : ℕ, u ∈ dissipationLevel S n₀ := by
    apply mem_iUnion.mp; rw [level_cover]; exact mem_univ _
  let d := selectorGrid m/4
  have hd : 0 < d := by dsimp [d]; positivity [selectorGrid_pos m]
  let j := ⌊x/d⌋
  have hl : (j:ℝ)*d ≤ x := (le_div_iff₀ hd).mp (Int.floor_le _)
  have hu : x < ((j:ℝ)+1)*d := (div_lt_iff₀ hd).mp (Int.lt_floor_add_one _)
  exact mem_iUnion.mpr ⟨(n₀,n,m,j,b₀),⟨(u,x),(selectorPiece_mem (u,x)).mpr ⟨hn₀,⟨hl,hu.le⟩,hf,hB⟩,rfl⟩⟩

end Muskat.Two
