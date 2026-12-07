module

public import Muskat.Two.EnergyTime
public import Muskat.Two.TimeMoments

@[expose] public section

/-! The physical graph law on arbitrary compact bounded-energy time
subintervals of an unequal-viscosity flow, including one-sided endpoints. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric Muskat.Proof InnerProductSpace
open scoped Topology ContDiff

namespace Muskat.Two

open Classical in
def physicalStreamAt {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) (t : ℝ) : ℂ → ℝ :=
  if ht : t ∈ I then (hydraulicState S hμ ⟨t,ht⟩).physical else 0

theorem physicalStreamAt_mem {I : Set ℝ} (S : TwoFluid I) (hμ : S.μLower ≠ S.μUpper) {t : ℝ} (ht : t ∈ I) :
    physicalStreamAt S hμ t = (hydraulicState S hμ ⟨t,ht⟩).physical := dif_pos ht

theorem HydraulicState.physical_continuous {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (H : HydraulicState S t) :
    Continuous H.physical := H.stream_cont.sub (continuous_const.mul Complex.continuous_re)

theorem HydraulicState.physical_pairing {I : Set ℝ} {S : TwoFluid I} {t : ℝ} (H : HydraulicState S t) :
    IsPhysicalStream (S.u t) H.physical := by
  intro φ hφ
  obtain ⟨hx,hy⟩ := H.physical_gradient.2 φ hφ
  simp only [neg_mul,Complex.neg_re,Complex.neg_im,Complex.I_mul_re,Complex.I_mul_im,neg_neg,integral_neg] at hx hy
  exact ⟨hy.symm,by linarith⟩

theorem physicalFlux_continuousOn {a b c d P : ℝ} (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper)
    (hJ : Icc c d ⊆ Icc a b) (hP : ∀ t (ht : t ∈ Icc c d), (⟨t,hJ ht⟩ : Icc a b) ∈ dissipationLevel S P)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) :
    ContinuousOn (streamFluxMoment S.f (physicalStreamAt S hμ) η) (Icc c d) := by
  let J := Icc c d
  let j (p : J) : Icc a b := ⟨p,hJ p.property⟩
  let i (p : J) : dissipationLevel S P := ⟨j p,hP p p.property⟩
  have cj : Continuous j := continuous_subtype_val.subtype_mk _
  have ci : Continuous i := cj.subtype_mk _
  have cg : Continuous (fun p : J × ℝ => S.f p.1 p.2) := (continuousHeight S).comp ((cj.comp continuous_fst).prodMk continuous_snd)
  let z (p : J × ℝ) : ℂ := ⟨p.2,S.f p.1 p.2⟩
  have cz : Continuous z := Complex.equivRealProdCLM.symm.continuous.comp (continuous_snd.prodMk cg)
  let V (t : J) (x : ℝ) := (physicalStreamAt S hμ t) ⟨x,S.f t x⟩
  have hc : Continuous (Function.uncurry V) := by
    have H := (Complex.continuous_re.comp (hydraulicContinuousOnLevel S hμ P)).comp ((ci.comp continuous_fst).prodMk cz)
    have h' := H.sub ((continuous_const (y := hydraulicSlope S)).mul continuous_snd)
    apply h'.congr
    intro p
    change _ = physicalStreamAt S hμ p.1 (z p)
    rw [physicalStreamAt_mem S hμ (hJ p.1.property)]
    rfl
  apply continuousOn_iff_continuous_restrict.mpr
  change Continuous (fun t : J => ∫ x,V t x*deriv η x)
  simpa only [mul_comm _ (deriv η _)] using continuous_integral_test hc (deriv_test hη)

/-- Each compactly supported test sees the ordinary graph-moment derivative
on any compact time interval contained in a dissipation sublevel. -/
theorem unequalGraphMoment_hasDerivWithinAt {a b c d P : ℝ} (hab : a ≤ b) (hcd : c < d)
    (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper) (hJ : Icc c d ⊆ Icc a b)
    (hP : ∀ t (ht : t ∈ Icc c d), (⟨t,hJ ht⟩ : Icc a b) ∈ dissipationLevel S P)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) {t : ℝ} (ht : t ∈ Icc c d) :
    HasDerivWithinAt (heightMoment S.f η) (-streamFluxMoment S.f (physicalStreamAt S hμ) η t) (Icc c d) t := by
  apply timeMoment_of_weak hcd ((heightMoment_continuous S hη).mono hJ) (physicalFlux_continuousOn S hμ hJ hP hη) _ ht
  intro τ hτ
  have hw (v) (hv : v ∈ Icc a b) : Continuous (physicalStreamAt S hμ v) := by
    rw [physicalStreamAt_mem S hμ hv]; exact HydraulicState.physical_continuous _
  have hs (v) (hv : v ∈ Icc a b) : IsPhysicalStream (S.u v) (physicalStreamAt S hμ v) := by
    rw [physicalStreamAt_mem S hμ hv]; exact HydraulicState.physical_pairing _
  have h := weakGraphMoment_of_stream hab S hw hs hη (testOn_mono hτ (interior_mono hJ))
  have he (f g : ℝ → ℝ) (hf : tsupport f ⊆ Icc c d) :
      (∫ v in Icc a b,f v*g v) = ∫ v in Icc c d,f v*g v := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b) (fun v hv => by
        rw [image_eq_zero_of_notMem_tsupport (fun hz => hv (hJ (hf hz))),zero_mul]),
      setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc c d) (fun v hv => by
        rw [image_eq_zero_of_notMem_tsupport (fun hz => hv (hf hz)),zero_mul])]
  simpa only [he (deriv τ) _ (tsupport_deriv_subset.trans (hτ.2.2.trans interior_subset)),he τ _ (hτ.2.2.trans interior_subset)] using h

/-- Integrated unequal-viscosity graph law, with either time endpoint allowed. -/
theorem unequalTraceTransport {a b c d P : ℝ} (hab : a ≤ b) (hcd : c < d)
    (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper) (hJ : Icc c d ⊆ Icc a b)
    (hP : ∀ t (ht : t ∈ Icc c d), (⟨t,hJ ht⟩ : Icc a b) ∈ dissipationLevel S P)
    {η : ℝ → ℝ} (hη : IsTestOn univ η) {s t : ℝ} (hs : s ∈ Icc c d) (ht : t ∈ Icc c d) :
    heightMoment S.f η t-heightMoment S.f η s = -(∫ v in s..t, streamFluxMoment S.f (physicalStreamAt S hμ) η v) := by
  have hI : uIcc s t ⊆ Icc c d := uIcc_subset_Icc hs ht
  have hder (v) (hv : v ∈ uIcc s t) := (unequalGraphMoment_hasDerivWithinAt hab hcd S hμ hJ hP hη (hI hv)).mono hI
  rw [← intervalIntegral.integral_neg]
  symm
  apply intervalIntegral.integral_eq_sub_of_hasDeriv_right ((heightMoment_continuous S hη).mono (hI.trans hJ))
  · intro v hv
    exact ((hder v ⟨hv.1.le,hv.2.le⟩).hasDerivAt (Icc_mem_nhds hv.1 hv.2)).hasDerivWithinAt
  · exact ((physicalFlux_continuousOn S hμ hJ hP hη).mono hI).neg.intervalIntegrable

end Muskat.Two
