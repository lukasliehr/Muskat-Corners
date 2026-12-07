module

public import Mathlib

@[expose] public section

/-! # Continuation of singleton fibers over a connected open target -/

set_option autoImplicit false
noncomputable section

open Set Filter
open scoped Topology

namespace Muskat.Proof

/-- Over a connected target, a compact source whose relevant points have locally
injective open inverses has one preimage in every fiber if one fiber is a singleton. -/
theorem singleton_fibers_of_compact {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {K : Set X} {U : Set Y} {f : X → Y}
    (hK : IsCompact K) (cf : ContinuousOn f K) (hU : IsOpen U) (hconn : IsPreconnected U)
    (hop : ∀ x ∈ K, f x ∈ U → ∀ V ∈ 𝓝 x, f '' (V ∩ K) ∈ 𝓝 (f x))
    (hinj : ∀ x ∈ K, f x ∈ U → ∃ V ∈ 𝓝 x, InjOn f (V ∩ K))
    (hone : ∃ w ∈ U, ∃! x, x ∈ K ∧ f x = w) : ∀ w ∈ U, ∃! x, x ∈ K ∧ f x = w := by
  let E := {w : Y | ∃! x, x ∈ K ∧ f x = w}
  have h₁ : IsOpen (U ∩ E) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨hw, x, ⟨hx, hfx⟩, hu⟩
    obtain ⟨V,hV,hVI⟩ := hinj x hx (hfx ▸ hw)
    obtain ⟨O,hOV,hO,hxO⟩ := mem_nhds_iff.mp hV
    have hC := ((hK.diff hO).image_of_continuousOn (cf.mono sdiff_subset)).isClosed
    have hN : w ∉ f '' (K \ O) := by
      rintro ⟨y,hy,hyw⟩
      exact hy.2 (hu y ⟨hy.1,hyw⟩ ▸ hxO)
    have hI := hop x hx (hfx ▸ hw) O (hO.mem_nhds hxO)
    rw [hfx] at hI
    filter_upwards [hU.mem_nhds hw, hC.isOpen_compl.mem_nhds hN, hI] with w' hw' hfar hloc
    obtain ⟨y,hy,rfl⟩ := hloc
    refine ⟨hw', y, ⟨hy.2,rfl⟩, fun z hz => ?_⟩
    have hz' : z ∈ O := by
      by_contra hn
      exact hfar ⟨z,⟨hz.1,hn⟩,hz.2⟩
    exact hVI ⟨hOV hz',hz.1⟩ ⟨hOV hy.1,hy.2⟩ hz.2
  have h₂ : IsOpen (U ∩ Eᶜ) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro w ⟨hw,hn⟩
    by_cases hpre : w ∈ f '' K
    · obtain ⟨x,hx,hfx⟩ := hpre
      have hm : ∃ y ∈ K, f y = w ∧ y ≠ x := by
        by_contra! h
        exact hn ⟨x, ⟨hx,hfx⟩, fun y hy => h y hy.1 hy.2⟩
      obtain ⟨y,hy,hfy,hne⟩ := hm
      obtain ⟨V,hV,W,hW,hdis⟩ := Filter.disjoint_iff.mp (disjoint_nhds_nhds.mpr hne)
      have A := hop y hy (hfy ▸ hw) V hV
      have B := hop x hx (hfx ▸ hw) W hW
      rw [hfy] at A
      rw [hfx] at B
      filter_upwards [hU.mem_nhds hw,A,B] with w' hw' a b
      obtain ⟨y',hy',hy'w⟩ := a
      obtain ⟨x',hx',hx'w⟩ := b
      refine ⟨hw',fun H => ?_⟩
      have eq := ExistsUnique.unique H (show y' ∈ K ∧ f y' = w' from ⟨hy'.2,hy'w⟩) ⟨hx'.2,hx'w⟩
      exact Set.disjoint_left.mp hdis hy'.1 (eq ▸ hx'.1)
    · filter_upwards [hU.mem_nhds hw, (hK.image_of_continuousOn cf).isClosed.isOpen_compl.mem_nhds hpre] with w' hw' he
      exact ⟨hw',fun ⟨x,hx,_⟩ => he ⟨x,hx.1,hx.2⟩⟩
  have hcov : U ⊆ (U ∩ E) ∪ (U ∩ Eᶜ) := fun w hw => by by_cases h : w ∈ E; exact Or.inl ⟨hw,h⟩; exact Or.inr ⟨hw,h⟩
  have hd : Disjoint (U ∩ E) (U ∩ Eᶜ) := disjoint_left.mpr (fun _ a b => b.2 a.2)
  rcases hconn.subset_or_subset h₁ h₂ hd hcov with h | h
  · exact fun _ hw => (h hw).2
  · obtain ⟨w,hw,H⟩ := hone
    exact ((h hw).2 H).elim

end Muskat.Proof
