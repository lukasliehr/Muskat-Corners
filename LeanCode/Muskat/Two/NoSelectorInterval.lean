module

public import Muskat.Two.SelectorBand

@[expose] public section

/-! No continuous family of centers can satisfy the flux and finite-secant tests on an interval. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

theorem no_selector_interval {a b l u P : ℝ} (hab : a ≤ b) (hlu : l < u)
    (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper) (hJ : Icc l u ⊆ Icc a b)
    (hP : ∀ t (ht : t ∈ Icc l u), (⟨t,hJ ht⟩ : Icc a b) ∈ dissipationLevel S P)
    {ξ : ℝ → ℝ} (hc : ContinuousOn ξ (Icc l u)) {M : ℝ → ℝ → ℝ} (hM : ∀ r > 0, ContinuousOn (fun t => M t r) (Icc l u))
    {L ε R δ c a₀ k θ : ℝ} {sign : Bool} (hε : 0 < ε) (hR : 0 < R) (hδ : 0 < δ)
    (hC : 0 < c) (h₀ : 0 < a₀) (hk : k < 2) (hθ : 0 < θ) (hθ₁ : θ ≤ 1/4)
    (hsmall : ε*(3*c*θ^2*selectorNorm vertexTest+6*selectorNorm flankTest*selectorNorm (deriv vertexTest)) <
      c*δ*θ^2)
    (hfit : ∀ t ∈ Icc l u, ∃ p q, FlankFits (S.f t) (ξ t) L ε R p q ∧ δ ≤ |q-p|)
    (hbound : ∀ t ∈ Icc l u, SelectorBounds (auxiliaryTrace S hμ t) (M t) (ξ t) θ c a₀ k R sign) : False := by
  let J := Icc l u
  let x := ξ l
  let N := selectorNorm flankTest
  let N₀ := selectorNorm vertexTest
  let N₁ := selectorNorm (deriv vertexTest)
  have hN₀ : 0 ≤ N₀ := selectorNorm_nonneg _
  have hN₁ : 0 ≤ N₁ := selectorNorm_nonneg _
  have hN : 0 ≤ N := selectorNorm_nonneg _
  have hl : l ∈ J := ⟨le_rfl,hlu.le⟩
  have hu : u ∈ J := ⟨hlu.le,le_rfl⟩
  have cs (t : ℝ) (ht : t ∈ J) : Continuous (S.f t) := (S.lipschitz.choose_spec t (hJ ht)).continuous
  have hW (t : ℝ) (ht : t ∈ J) : Continuous (auxiliaryTrace S hμ t) := by
    have H := (hydraulicState S hμ ⟨t,hJ ht⟩).stream_cont.comp
      (Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk (cs t ht)))
    exact H.congr (fun z => (auxiliaryTrace_at S hμ (hJ ht) z).symm)
  have hwin : ∃ r > 0, 3*r ≤ R ∧ 6*N*ε*r^2 < c*a₀*(u-l)*r^k := by
    have hp : 0 < 2-k := sub_pos.mpr hk
    have hlim : Tendsto (fun r : ℝ => 6*N*ε*r^(2-k)) (𝓝[>] 0) (𝓝 0) := by
      have hh := ((Real.continuous_rpow_const hp.le).continuousAt (x := 0)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      simpa only [Real.zero_rpow hp.ne',mul_zero] using hh.const_mul (6*N*ε)
    have hsm := hlim.eventually_lt_const (mul_pos (mul_pos hC h₀) (sub_pos.mpr hlu))
    have hh : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Ioc 0 (R/3) ∧ 6*N*ε*r^(2-k) < c*a₀*(u-l) := by
      filter_upwards [Ioc_mem_nhdsGT (show 0<R/3 by positivity),hsm] with r hR hle; exact ⟨hR,hle⟩
    obtain ⟨r,hrr,hp'⟩ := hh.exists
    have hr' : 0 < r := hrr.1
    refine ⟨r,hr',by linarith [hrr.2],?_⟩
    have Hr := mul_lt_mul_of_pos_right hp' (Real.rpow_pos_of_pos hr' k)
    rw [mul_assoc (6*N*ε),←Real.rpow_add hr',sub_add_cancel,Real.rpow_two] at Hr
    exact Hr
  obtain ⟨r,hr,hrR,hrsmall⟩ := hwin
  let d := θ*r
  have hd : 0 < d := mul_pos hθ hr
  have hdr : d ≤ r/4 := by dsimp [d]; nlinarith [mul_le_mul_of_nonneg_right hθ₁ hr.le]
  have hrJ : r ∈ Ioc 0 R := ⟨hr,by linarith⟩
  let f (t : ℝ) := |ξ t-x|
  obtain ⟨τ,hτ,htrack,hex⟩ := first_selector_band (d := d) hlu.le hd ((hc.sub continuousOn_const).abs : ContinuousOn f J)
    (show f l=0 by simp [f,x])
  have hsub : Icc l τ ⊆ J := Icc_subset_Icc_right hτ.2
  have hlo τ (hJ' : τ ∈ J) (track : |ξ τ-x| ≤ d) :
      |selectorHeight flankTest (S.f τ) x r| ≤ 3*N*ε*r^2 := by
    obtain ⟨p,q,hf,_⟩ := hfit _ hJ'
    exact flank_moment_small (cs _ hJ') hf hε.le hr hrR (by simpa only [abs_sub_comm] using track.trans hdr)
  let m := fun t => M t r
  let T (t : ℝ) := selectorPair (deriv flankTest) (auxiliaryTrace S hμ t) x r
  let F (t : ℝ) := selectorHeight flankTest (S.f t) x r
  obtain ⟨hTc,law⟩ := selector_transport hab hlu S hμ hJ hP (bump_univ flankBump) hr x
  have hsign (t : ℝ) (ht : t ∈ Icc l τ) : c*m t ≤ selectorSign sign*T t := by
    let v := (x-ξ t)/r
    have hv : |v| ≤ θ := by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,abs_sub_comm]; exact htrack _ ht
    have hh := ((hbound t (hsub ht)) r hrJ).1 v hv
    have he : ξ t+r*v = x := by dsimp [v]; field_simp; ring
    rw [he] at hh; exact hh
  have hI : uIcc l τ ⊆ J := uIcc_subset_Icc hl hτ
  have im : IntervalIntegrable m volume l τ := ((hM r hr).mono hI).intervalIntegrable
  have it : IntervalIntegrable T volume l τ := (hTc.mono hI).intervalIntegrable
  let D := ∫ t in l..τ, m t
  have hB : c*D ≤ 6*N*ε*r^2 := by
    have Ht := intervalIntegral.integral_mono_on hτ.1 (im.const_mul c) (it.const_mul (selectorSign sign)) hsign
    change (∫ t in l..τ, c*m t) ≤ ∫ t in l..τ, selectorSign sign*T t at Ht
    rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at Ht
    have law' : F τ-F l = -(∫ t in l..τ, T t) := law hl hτ
    have habs : selectorSign sign*(∫ t in l..τ, T t) ≤ |F τ|+|F l| := by
      apply (le_abs_self _).trans
      rw [abs_mul,abs_selectorSign,one_mul,← abs_neg (∫ t in l..τ, T t),←law']
      exact abs_sub _ _
    have hl' := hlo l hl (by simp [x,hd.le])
    have hu' := hlo τ hτ (htrack τ ⟨hτ.1,le_rfl⟩)
    change |F l| ≤ _ at hl'; change |F τ| ≤ _ at hu'
    dsimp only [D]; linarith
  rcases hex with rfl | hex
  · have H0 := intervalIntegral.integral_mono_on hτ.1 (f := fun _ => a₀*r^k) intervalIntegrable_const im
      (fun t ht => ((hbound t (hsub ht)) r hrJ).2.1)
    rw [intervalIntegral.integral_const,smul_eq_mul] at H0
    change (τ-l)*(a₀*r^k) ≤ D at H0
    nlinarith only [mul_le_mul_of_nonneg_left H0 hC.le,hB,hrsmall]
  · let Q (t : ℝ) := selectorPair (deriv vertexTest) (auxiliaryTrace S hμ t) x d
    let B (t : ℝ) := selectorHeight vertexTest (S.f t) x d
    obtain ⟨hQc,law'⟩ := selector_transport hab hlu S hμ hJ hP (bump_univ vertexBump) hd x
    have iq : IntervalIntegrable Q volume l τ := (hQc.mono hI).intervalIntegrable
    have bound (t : ℝ) (ht : t ∈ Icc l τ) : |Q t| ≤ N₁*m t :=
      band_vertex_flux (hW t (hsub ht)) (hbound t (hsub ht)) hrJ hθ (by rw [abs_sub_comm x (ξ t)]; exact htrack t ht)
    have hQ : |B τ-B l| ≤ N₁*D := by
      have H' : B τ-B l = -(∫ u in l..τ, Q u) := law' hl hτ
      rw [H',abs_neg]
      apply (intervalIntegral.abs_integral_le_integral_abs hτ.1).trans
      have h := intervalIntegral.integral_mono_on hτ.1 iq.abs (im.const_mul N₁) bound
      exact h.trans_eq (intervalIntegral.integral_const_mul ..)
    obtain ⟨p,q,hfit₀,hgap⟩ := hfit l hl
    have hB₀ : |B l-(q-p)*d^2| ≤ N₀*ε*d^2 := initial_vertex_moment (cs _ hl) hfit₀ hε.le hd (by linarith)
    obtain ⟨p',q',hfit₁,_⟩ := hfit τ hτ
    have hB₁ : |B τ| ≤ 2*N₀*ε*d^2 := exit_vertex_moment (cs _ hτ) hfit₁ hε.le hd (by linarith) ((abs_sub_comm ..).trans hex)
    have hj : δ*d^2 ≤ |(q-p)*d^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg d)]; exact mul_le_mul_of_nonneg_right hgap (sq_nonneg _)
    have hj' : |(q-p)*d^2| ≤ |B l-(q-p)*d^2| + |B τ| + |B τ-B l| := by
      have h1 := abs_sub (B l) (B l-(q-p)*d^2)
      have h2 := abs_sub (B τ) (B τ-B l)
      rw [sub_sub_cancel] at h1 h2
      linarith
    have Hsum : δ*d^2 ≤ 3*N₀*ε*d^2+N₁*D := by linarith
    have hbad := mul_le_mul_of_nonneg_left Hsum hC.le
    have hgood := mul_le_mul_of_nonneg_left hB hN₁
    have hstrict := mul_lt_mul_of_pos_right hsmall (sq_pos_of_pos hr)
    change ε*(3*c*θ^2*N₀+6*N*N₁)*r^2 < c*δ*θ^2*r^2 at hstrict
    dsimp only [d] at hbad
    nlinarith only [hbad,hgood,hstrict]

end Muskat.Two
