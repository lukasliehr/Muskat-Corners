module

public import Muskat.Analysis.ClippedFlux
public import Muskat.Analysis.SectionEnergy
public import Muskat.Analysis.RectangleSlices

@[expose] public section

/-! # Removing the positive-phase cutoff from the rectangular Green identity -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof

def greenGradient (F : ℂ → ℂ) (V q : ℂ → ℝ) (z : ℂ) :=
  q z^2*(chartJacobian F z*gradientPair V V (F z))

def greenPotential (F : ℂ → ℂ) (V q : ℂ → ℝ) (z : ℂ) :=
  q z^2*(V (F z)*chartJacobian F z)

def greenError (F : ℂ → ℂ) (V q : ℂ → ℝ) (z : ℂ) :=
  2*q z*V (F z)*(fderiv ℝ q z 1*fluxX F V z + fderiv ℝ q z Complex.I*fluxY F V z)

def greenBottom (F : ℂ → ℂ) (V q : ℂ → ℝ) (t x : ℝ) :=
  q ⟨x,t⟩^2*V (F ⟨x,t⟩)*fluxY F V ⟨x,t⟩

def clipRatio (τ v : ℝ) := phaseClip τ v/v

theorem clipRatio_le_one {τ v : ℝ} (ht : 0 < τ) (hv : 0 ≤ v) : clipRatio τ v ∈ Icc 0 1 := by
  by_cases h : v=0
  · simp [clipRatio,h]
  · have H := phaseClip_bounds ht hv
    exact ⟨div_nonneg H.1 hv,(div_le_one (lt_of_le_of_ne hv (Ne.symm h))).mpr
      (H.2.trans (mul_le_of_le_one_right hv (smoothTransition.le_one _)))⟩

theorem clipRatio_limit {v : ℝ} (hv : 0 < v) : Tendsto (fun τ => clipRatio τ v) (𝓝[>] 0) (𝓝 1) := by
  simpa only [clipRatio,div_self hv.ne'] using (phaseClip_limit hv.le).div_const v

theorem clip_derivative_limit {v : ℝ} (hv : 0 < v) :
    Tendsto (fun τ => smoothTransition (v/τ-1)) (𝓝[>] 0) (𝓝 1) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0),
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (half_pos hv))] with τ ht ht'
  apply Eq.symm
  apply smoothTransition.one_of_one_le
  have H := (le_div_iff₀ (show 0<τ from ht)).mpr (by linarith [show τ < v/2 from ht'] : 2*τ ≤ v)
  linarith

theorem multiply_clip_limit {X : Type*} [MeasurableSpace X] {μ : Measure X} {v A : X → ℝ}
    (hm : Measurable v) (hn : ∀ x, 0 ≤ v x) (hi : Integrable A μ) (hz : ∀ x, v x=0 → A x=0)
    (k : ℝ → ℝ → ℝ) (hk : ∀ τ > 0, Measurable (k τ))
    (hbound : ∀ τ > 0, ∀ v ≥ 0, k τ v ∈ Icc 0 1)
    (hlim : ∀ v > 0, Tendsto (fun τ => k τ v) (𝓝[>] 0) (𝓝 1)) :
    Tendsto (fun τ => ∫ x, k τ (v x)*A x ∂μ) (𝓝[>] 0) (𝓝 (∫ x, A x ∂μ)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun x => |A x|) ?_ ?_ hi.abs ?_
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with τ ht
    exact ((hk τ ht).comp hm).aestronglyMeasurable.mul hi.aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with τ ht
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hbound τ ht _ (hn _)).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hbound τ ht _ (hn _)).2
  · filter_upwards with x
    rcases (hn x).eq_or_lt with he | hp
    · simp [hz x he.symm]
    · simpa only [one_mul] using (hlim _ hp).mul_const (A x)

/-- A fixed positive-height rectangle admits the full exterior energy test.
At zero height of V its gradient vanishes and all three energy terms vanish. -/
theorem unclipped_rectangle_green {F : ℂ → ℂ} {V q : ℂ → ℝ} {R t : ℝ}
    (hR : 0 ≤ R) (ht : t ≤ R) (hc : Continuous (V ∘ F)) (hn : ∀ z, 0 ≤ V z)
    (hreg : ∀ z ∈ upperRect R t, 0 < V (F z) →
      ContDiffAt ℝ 1 q z ∧ ContDiffAt ℝ 2 F z ∧ ContDiffAt ℝ 2 V (F z) ∧ (Δ V) (F z) = 1)
    (hside : ∀ s ∈ Icc t R, q ⟨R,s⟩ = 0 ∧ q ⟨-R,s⟩ = 0)
    (htop : ∀ s ∈ Icc (-R) R, V (F ⟨s,R⟩) = 0)
    (hA : IntegrableOn (greenGradient F V q) (upperRect R t))
    (hB : IntegrableOn (greenPotential F V q) (upperRect R t))
    (hE : IntegrableOn (greenError F V q) (upperRect R t))
    (hG : IntegrableOn (greenBottom F V q t) (Icc (-R) R)) :
    (∫ z in upperRect R t, greenGradient F V q z) + (∫ z in upperRect R t, greenPotential F V q z) +
      (∫ z in upperRect R t, greenError F V q z) = -(∫ x in Icc (-R) R, greenBottom F V q t x) := by
  let v := V ∘ F
  let β (τ u : ℝ) := smoothTransition (u/τ-1)
  have hβ (τ : ℝ) : Measurable (β τ) := smoothTransition.continuous.measurable.comp
    ((measurable_id.div_const _).sub measurable_const)
  have hk (τ : ℝ) : Measurable (clipRatio τ) := ((phaseClip_smooth τ).continuous.measurable.div measurable_id)
  have h₁ := multiply_clip_limit (v := v) hc.measurable (fun _ => hn _) hA (by
    intro z hz
    have hm : IsLocalMin V (F z) := Eventually.of_forall (fun w => (show V (F z)=0 from hz) ▸ hn w)
    simp [greenGradient,gradientPair,spatialD,hm.fderiv_eq_zero]) β (fun τ _ => hβ τ)
    (fun τ _ u _ => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩) (fun _ hv => clip_derivative_limit hv)
  have ratio {X : Type} [MeasurableSpace X] {μ : Measure X} {v A : X → ℝ}
      (hm : Measurable v) (hn : ∀ x, 0 ≤ v x) (hi : Integrable A μ) (hz : ∀ x, v x=0 → A x=0) :=
    multiply_clip_limit hm hn hi hz clipRatio (fun τ _ => hk τ) (fun _ ht _ hv => clipRatio_le_one ht hv) (fun _ hv => clipRatio_limit hv)
  have h₂ := ratio (v := v) (A := greenPotential F V q) (μ := volume.restrict (upperRect R t)) hc.measurable (fun _ => hn _) hB (fun z hz => by simp [greenPotential,show V (F z)=0 from hz])
  have h₃ := ratio (v := v) (A := greenError F V q) (μ := volume.restrict (upperRect R t)) hc.measurable (fun _ => hn _) hE (fun z hz => by simp [greenError,show V (F z)=0 from hz])
  have hline : Continuous (fun x : ℝ => (⟨x,t⟩:ℂ)) := by
    rw [show (fun x : ℝ => (⟨x,t⟩:ℂ)) = fun x : ℝ => (x:ℂ)+(t:ℂ)*Complex.I by funext x; apply Complex.ext <;> simp]; fun_prop
  have h₄ := ratio (v := fun x => v (⟨x,t⟩:ℂ)) (A := greenBottom F V q t) (μ := volume.restrict (Icc (-R) R)) (hc.comp hline).measurable (fun _ => hn _) hG (fun x hx => by
    simp [greenBottom,show V (F ⟨x,t⟩)=0 from hx])
  have he (τ : ℝ) (hτ : 0 < τ) (u : ℝ) (hu : 0 ≤ u) : clipRatio τ u*u = phaseClip τ u := by
    rcases hu.eq_or_lt with he | hp
    · simp [← he,phaseClip_zero hτ hτ.le]
    · exact div_mul_cancel₀ _ hp.ne'
  apply tendsto_nhds_unique_of_eventuallyEq ((h₁.add h₂).add h₃) h₄.neg
  filter_upwards [self_mem_nhdsWithin (a := (0:ℝ)) (s := Ioi 0)] with τ hτ
  have green := clipped_rectangle_green hR ht (show 0<τ from hτ) hc (q := q) (fun z hz => by
    by_cases h : V (F z) < τ
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (hreg z hz (lt_of_lt_of_le hτ (le_of_not_gt h)))))
    hside (fun x hx => by rw [htop x hx,phaseClip_zero hτ (by exact le_of_lt hτ),mul_zero])
  have hi {X : Type} [MeasurableSpace X] {μ : Measure X} {A k : X → ℝ} (hA : Integrable A μ)
      (hk : Measurable k) (hb : ∀ x, k x ∈ Icc 0 1) : Integrable (fun x => k x*A x) μ :=
    hA.bdd_mul (c := 1) hk.aestronglyMeasurable (ae_of_all _ fun x => by simpa [abs_of_nonneg (hb x).1] using (hb x).2)
  have i₁ := hi hA ((hβ τ).comp hc.measurable) (fun z => ⟨smoothTransition.nonneg _,smoothTransition.le_one _⟩)
  have i₂ := hi hB ((hk τ).comp hc.measurable) (fun z => clipRatio_le_one hτ (hn _))
  have i₃ := hi hE ((hk τ).comp hc.measurable) (fun z => clipRatio_le_one hτ (hn _))
  change IntegrableOn (fun z => β τ (v z)*greenGradient F V q z) (upperRect R t) at i₁
  change IntegrableOn (fun z => clipRatio τ (v z)*greenPotential F V q z) (upperRect R t) at i₂
  change IntegrableOn (fun z => clipRatio τ (v z)*greenError F V q z) (upperRect R t) at i₃
  change ((∫ z in upperRect R t, β τ (v z)*greenGradient F V q z) + _) + _ = -_
  have i₁₂ : IntegrableOn (fun z => β τ (v z)*greenGradient F V q z + clipRatio τ (v z)*greenPotential F V q z)
      (upperRect R t) := i₁.add i₂
  rw [← integral_add i₁ i₂,← integral_add i₁₂ i₃]
  calc
    _ = ∫ z in upperRect R t, phaseFluxDensity F V q τ z := by
      apply integral_congr_ae; filter_upwards with z
      dsimp only [Pi.add_apply,phaseFluxDensity,greenGradient,greenPotential,greenError,β,v,Function.comp_apply]
      have h := he τ hτ (V (F z)) (hn _)
      linear_combination (q z^2*chartJacobian F z+2*q z*(fderiv ℝ q z 1*fluxX F V z+fderiv ℝ q z Complex.I*fluxY F V z))*h
    _ = _ := green.trans (by
      congr 1; apply integral_congr_ae; filter_upwards with x
      dsimp only [greenBottom,v,Function.comp_apply]
      have h := he τ hτ (V (F ⟨x,t⟩)) (hn _)
      linear_combination -(q ⟨x,t⟩^2*fluxY F V ⟨x,t⟩)*h)

end Muskat.Proof
