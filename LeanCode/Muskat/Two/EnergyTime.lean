module

public import Muskat.Two.HydraulicLimit

@[expose] public section

/-! Dissipation is lower semicontinuous in time. On every energy sublevel
the continuous hydraulic coordinate depends jointly continuously on time
and space, including relative endpoints. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

def dissipationExponent {I : Set ℝ} (S : TwoFluid I) := (dissipation_cover S).choose

def dissipationLevel {I : Set ℝ} (S : TwoFluid I) (P : ℝ) : Set I :=
  {t | DissipationBound S (dissipationExponent S) P t}

theorem sliceDissipation_nonneg {I : Set ℝ} (S : TwoFluid I) (t R : ℝ) : 0 ≤ sliceDissipation S t R :=
  integral_nonneg fun z => mul_nonneg ((lt_min S.viscosities.1 S.viscosities.2).le.trans (phase_range _ _ _ z).1) (sq_nonneg _)

theorem dissipationLevel_nonneg {I : Set ℝ} {S : TwoFluid I} {P : ℝ} {t : I} (ht : t ∈ dissipationLevel S P) :
    0 ≤ P := by simpa only [Real.one_rpow,mul_one] using (sliceDissipation_nonneg S t 1).trans (ht 1 le_rfl)

def dissipationSize {I : Set ℝ} (S : TwoFluid I) (t : I) := sSup (Set.range (fun R : Ici (1:ℝ) =>
  sliceDissipation S t R/(R:ℝ)^(2*dissipationExponent S)))

theorem mem_level_iff {I : Set ℝ} (S : TwoFluid I) (P : ℝ) (t : I) :
    t ∈ dissipationLevel S P ↔ dissipationSize S t ≤ P := by
  obtain ⟨Q,_,hQ⟩ := (dissipation_cover S).choose_spec.2.2 t t.property
  let f (R : Ici (1:ℝ)) := sliceDissipation S t R/(R:ℝ)^(2*dissipationExponent S)
  have he (R : Ici (1:ℝ)) := Real.rpow_pos_of_pos (zero_lt_one.trans_le R.property) (2*dissipationExponent S)
  have non : (Set.range f).Nonempty := ⟨f ⟨1,mem_Ici.mpr le_rfl⟩,mem_range_self _⟩
  have bound : BddAbove (Set.range f) := ⟨Q,by
    rintro _ ⟨R,rfl⟩
    exact (div_le_iff₀ (he R)).mpr (hQ R R.property)⟩
  constructor
  · intro h
    apply csSup_le non
    rintro _ ⟨R,rfl⟩
    exact (div_le_iff₀ (he R)).mpr (h R R.property)
  · intro h R hr
    exact (div_le_iff₀ (he ⟨R,hr⟩)).mp ((le_csSup bound (mem_range_self (⟨R,hr⟩ : Ici (1:ℝ)))).trans h)

theorem isClosed_dissipationLevel {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (P : ℝ) :
    IsClosed (dissipationLevel S P) := by
  apply isSeqClosed_iff_isClosed.mp
  intro tn t hn ht
  have exp := (dissipation_cover S).choose_spec
  exact (hydraulic_subsequence S exp.1 exp.2.1 (dissipationLevel_nonneg (hn 0)) ht
    (fun n => hydraulicState S hμ (tn n)) (hydraulicState S hμ t) hn (exp.2.2 t t.property)).1

theorem dissipation_lowerSemicontinuous {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) :
    LowerSemicontinuous (dissipationSize S) := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro P
  have he : dissipationSize S ⁻¹' Iic P = dissipationLevel S P := Set.ext fun t => (mem_level_iff S P t).symm
  exact he ▸ isClosed_dissipationLevel S hμ P

theorem level_cover {I : Set ℝ} (S : TwoFluid I) :
    (⋃ n : ℕ, dissipationLevel S n) = univ := by
  apply eq_univ_of_forall
  intro t
  obtain ⟨Q,_,hQ⟩ := (dissipation_cover S).choose_spec.2.2 t t.property
  obtain ⟨n,hn⟩ := exists_nat_ge Q
  apply mem_iUnion.mpr ⟨n,?_⟩
  intro R hR
  exact (hQ R hR).trans (mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (zero_le_one.trans hR) _))

/-- The locally bounded energy times form an open dense set, relative to
the full time interval. -/
theorem energyTime {I : Set ℝ} [BaireSpace I] (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) :
    let O := ⋃ n : ℕ, interior (dissipationLevel S n)
    IsOpen O ∧ Dense O :=
  ⟨isOpen_iUnion fun _ => isOpen_interior,
    dense_iUnion_interior_of_closed (fun n : ℕ => isClosed_dissipationLevel S hμ n) (level_cover S)⟩

def hydraulicCoordinate {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : I) (z : ℂ) : ℂ :=
  ⟨(hydraulicState S hμ t).stream z,(hydraulicState S hμ t).conjugate z⟩

theorem hydraulicContinuousOnLevel {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (P : ℝ) :
    Continuous (fun w : dissipationLevel S P × ℂ => hydraulicCoordinate S hμ w.1.1 w.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Filter.tendsto_of_subseq_tendsto
  intro seq hseq
  let tn (n) : I := (seq n).1.1
  let T := hydraulicState S hμ p.1.1
  have ht : Tendsto tn atTop (𝓝 p.1.1) := (continuous_subtype_val.comp continuous_fst |>.tendsto p).comp hseq
  have hz : Tendsto (fun n => (seq n).2) atTop (𝓝 p.2) := (continuous_snd.tendsto p).comp hseq
  have exp := (dissipation_cover S).choose_spec
  obtain ⟨_,s,hs,hw,hv⟩ := hydraulic_subsequence S exp.1 exp.2.1 (dissipationLevel_nonneg p.1.property)
    ht (fun n => hydraulicState S hμ (tn n)) T (fun n => (seq n).1.property) (exp.2.2 p.1.1 p.1.1.property)
  have hzs := hz.comp hs.tendsto_atTop
  have h₁ := hw.tendsto_comp T.stream_cont.continuousAt hzs
  have h₂ := hv.tendsto_comp T.conjugate_cont.continuousAt hzs
  exact ⟨s,(Complex.equivRealProdCLM.symm.continuous.tendsto (T.stream p.2,T.conjugate p.2)).comp (h₁.prodMk_nhds h₂)⟩

end Muskat.Two
