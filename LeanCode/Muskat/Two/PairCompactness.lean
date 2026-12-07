module

public import Muskat.Two.ConjugateCompactness

@[expose] public section

/-! Compactness and passage to the weak system for conjugate pairs with
a common ellipticity range and locally uniformly bounded values. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory Metric
open scoped Topology ContDiff

namespace Muskat.Two

theorem locallyUniform_subseq {E F : Type*} [TopologicalSpace E] [UniformSpace F]
    {u : ℕ → E → F} {U : E → F} (h : TendstoLocallyUniformly u U atTop)
    {s : ℕ → ℕ} (hs : StrictMono s) : TendstoLocallyUniformly (u ∘ s) U atTop := by
  intro W hW x
  obtain ⟨O,hO,he⟩ := h W hW x
  exact ⟨O,hO,hs.tendsto_atTop.eventually he⟩

theorem conjugate_compactness {u v : ℕ → ℂ → ℝ} {D : ℕ → ℂ → ℂ}
    {c : ℕ → ℂ → ℝ} {m : ℂ → ℝ} {l M : ℝ} (hl : 0 < l) (hM : 0 < M)
    (hu : ∀ n, Continuous (u n)) (hv : ∀ n, Continuous (v n))
    (hU : ∀ n, WeakSpatialGradient (u n) (D n))
    (hV : ∀ n, WeakSpatialGradient (v n) (conjugateGradient (c n) (D n)))
    (hC : ∀ n, ConductiveGradient (c n) (D n))
    (hI : ∀ n, ConductiveGradient (fun z => (c n z)⁻¹) (conjugateGradient (c n) (D n)))
    (hc : ∀ n, Measurable (c n)) (hm : Measurable m)
    (he : ∀ n z, l ≤ c n z ∧ c n z ≤ M)
    (hlim : ∀ᵐ z : ℂ, Tendsto (fun n => c n z) atTop (𝓝 (m z)))
    (hb : ∀ K : Set ℂ, IsCompact K → ∃ A : ℝ, ∀ n z, z ∈ K → |u n z|+|v n z| ≤ A) :
    ∃ (s : ℕ → ℕ) (U V : ℂ → ℝ) (G : ℂ → ℂ), StrictMono s ∧ Continuous U ∧ Continuous V ∧
      TendstoLocallyUniformly (u ∘ s) U atTop ∧ TendstoLocallyUniformly (v ∘ s) V atTop ∧
      WeakLocally (D ∘ s) G ∧ WeakSpatialGradient U G ∧
      WeakSpatialGradient V (conjugateGradient m G) ∧ ConductiveGradient m G := by
  have bu (K : Set ℂ) (hK : IsCompact K) : ∃ A : ℝ, ∀ n z, z ∈ K → |u n z| ≤ A := by
    obtain ⟨A,hA⟩ := hb K hK
    exact ⟨A,fun n z hz => (le_add_of_nonneg_right (abs_nonneg _)).trans (hA n z hz)⟩
  have bv (K : Set ℂ) (hK : IsCompact K) : ∃ A : ℝ, ∀ n z, z ∈ K → |v n z| ≤ A := by
    obtain ⟨A,hA⟩ := hb K hK
    exact ⟨A,fun n z hz => (le_add_of_nonneg_left (abs_nonneg _)).trans (hA n z hz)⟩
  obtain ⟨s,U,hs,cU,hlu⟩ := elliptic_subsequence hl hM hu hU hC hc he bu
  have hi (n z) : M⁻¹ ≤ (c n z)⁻¹ ∧ (c n z)⁻¹ ≤ l⁻¹ :=
    ⟨inv_anti₀ (hl.trans_le (he n z).1) (he n z).2,inv_anti₀ hl (he n z).1⟩
  obtain ⟨p,V,hp,cV,hlv⟩ := elliptic_subsequence (inv_pos.mpr hM) (inv_pos.mpr hl)
    (u := v ∘ s) (fun n => hv (s n)) (fun n => hV (s n)) (fun n => hI (s n))
    (fun n => (hc (s n)).inv) (fun n => hi (s n)) (fun K hK => ⟨_, fun n => (bv K hK).choose_spec (s n)⟩)
  let t := s ∘ p
  have hB := local_energy_of_locally_bounded hl hM hU hC hc he bu
  obtain ⟨q,G,hq,hw⟩ := weakL2subseq (f := D ∘ t) (fun n K hK => (hU (t n) |>.1 K hK).2)
    (fun K hK => ⟨_,fun n => (hB K hK).choose_spec (t n)⟩)
  let j := t ∘ q
  have hj : StrictMono j := (hs.comp hp).comp hq
  have hgu : TendstoLocallyUniformly (u ∘ j) U atTop := locallyUniform_subseq hlu (hp.comp hq)
  have hgv : TendstoLocallyUniformly (v ∘ j) V atTop := locallyUniform_subseq hlv hq
  have hmem (n K) (hK : IsCompact K) := (hU (j n) |>.1 K hK).2
  have hE (K) (hK : IsCompact K) : ∃ B, ∀ n : ℕ, (∫ z in K, ‖D (j n) z‖^2) ≤ B :=
    ⟨_,fun n => (hB K hK).choose_spec (j n)⟩
  have ha (n : ℕ) (z : ℂ) : |c (j n) z| ≤ M := by
    rw [abs_of_pos (hl.trans_le (he _ _).1)]; exact (he _ _).2
  have hf : ∀ᵐ z : ℂ, Tendsto (fun n => c (j n) z) atTop (𝓝 (m z)) := hlim.mono fun _ hz => hz.comp hj.tendsto_atTop
  have hconj := hw.conjugate hmem hE (fun n => hc (j n)) hm ha hf
  exact ⟨j,U,V,G,hj,cU,cV,hgu,hgv,hw,
    weakGradient_limit (fun n => hu (j n)) cU hgu (fun n => hU (j n)) hw,
    weakGradient_limit (fun n => hv (j n)) cV hgv (fun n => hV (j n)) hconj,
    ConductiveGradient.limit hmem hE hw (fun n => hC (j n)) (fun n => hc (j n)) hm ha hf⟩

end Muskat.Two
