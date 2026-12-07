module

public import Muskat.One.ExteriorCost
public import Muskat.One.StaticRay
public import Muskat.One.HeightBootstrap
public import Muskat.One.UniformBootstrap

@[expose] public section

/-! # Closing the simultaneous bootstrap for the actual disk solutions -/

set_option autoImplicit false
noncomputable section
open Classical Set Filter MeasureTheory InnerProductSpace Metric Real
open scoped ENNReal NNReal Topology ContDiff Laplacian
namespace Muskat.Proof

theorem static_estimate_of_exterior {S : OneFluid} {x₀ mL mR : ℝ} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) (hs : InitialSides (S.f 0) x₀ mL mR)
    (exterior : ExteriorCostEstimate C S.lipschitz.choose_spec.continuous) :
    Nonempty (ScaledStaticEstimate C S.lipschitz.choose_spec.continuous) := by
  let L := S.lipschitz.choose
  have hL : LipschitzWith L (S.f 0) := S.lipschitz.choose_spec
  obtain ⟨δ,hδ,a₀,ha₀,hext⟩ := exterior
  obtain ⟨Y₀,hY₀,hgeo⟩ := C.uniform_chart_images hL.continuous hs
  obtain ⟨a₁,ha₁,ha₁',hgeo⟩ := hgeo ((1/16:ℝ)/4) (by norm_num)
  let a := min a₀ a₁
  have ha : 0 < a := lt_min ha₀ ha₁
  have ha' : 4*a ≤ 1 := by dsimp [a]; linarith [min_le_right a₀ a₁]
  have hsize (y : ℝ) (hy : y ∈ Ioc 0 Y₀) (z : ℂ) (hz : z ∈ lowerCap a) :
      ‖C.scaledMap y z‖ < (1/16:ℝ)/4 := hgeo hy.1 hy.2 z hz.2 ((mem_closedBall_zero_iff.mp hz.1).trans
        (mul_le_mul_of_nonneg_left (min_le_right ..) (by norm_num)))
  obtain ⟨r,hr,B,hB,D,hD,Y₁,hY₁,lower⟩ := hext ha (min_le_left ..)
  obtain ⟨b₁,hb₁,d₁,hd₁,e₁,he₁,W,hW,Y₂,hY₂,scalar⟩ :=
    C.scalar_trace_of_exterior hL hs hC.2.1 ha ha' hr.1 hr.2 hB hD
  obtain ⟨A,hA,Y₃,hY₃,height⟩ := C.height_bootstrap hC hs ha ha' hY₀ hsize
  obtain ⟨η,hη,improve⟩ := height δ hδ
  obtain ⟨P,hP,Y₄,hY₄,budget⟩ := C.scaled_radial_budget hs
  let Z := max P (max A W)
  have hZ : 0 < Z := hP.trans_le (le_max_left ..)
  obtain ⟨σ,hσ,M,hM,_,boot⟩ := uniform_scalar_bootstrap (a := 6*a/r^2) (by positivity) hb₁ hd₁ he₁ hη
  let scale := min Y₀ (min Y₁ (min Y₂ (min Y₃ Y₄)))
  let thresh := min σ (δ*(1/16:ℝ)^2/4)/Z
  have hscale : 0 < scale := lt_min hY₀ (lt_min hY₁ (lt_min hY₂ (lt_min hY₃ hY₄)))
  have htpos : 0 < thresh := div_pos (lt_min hσ (by have := hδ.1; positivity)) hZ
  refine ⟨⟨scale,thresh,a/8,M/π+2/a,hscale,htpos,by positivity,by have := zero_lt_one.trans_le hM; positivity,?_⟩⟩
  intro y hy hyS hI s hs₀ hload
  have hys : y ≤ Y₀ ∧ y ≤ Y₁ ∧ y ≤ Y₂ ∧ y ≤ Y₃ ∧ y ≤ Y₄ := by simpa [scale,le_min_iff] using hyS
  have hn : 0 ≤ C.normalizedIntegral y := mul_nonneg (div_nonneg (sq_nonneg _) hy.le) ENNReal.toReal_nonneg
  let K := Z*C.normalizedIntegral y
  have hrad := budget hy hys.2.2.2.2 hI (1:ℝ) ⟨zero_lt_one,le_rfl⟩
  have hr₁ : C.scaledRadius y 1 = 1 := by simp [CornerChart.scaledRadius,(C.rayRadius_positive hy).ne']
  have hPK : 1 ≤ P*C.normalizedIntegral y := by
    rw [hr₁,one_pow,mul_one] at hrad
    exact hrad.trans_eq (by unfold CornerChart.normalizedIntegral; ring)
  have hK : 1 ≤ K := hPK.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn)
  have hAK : A*C.normalizedIntegral y ≤ K := mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) hn
  have hWK : W*C.normalizedIntegral y ≤ K := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hn
  have hsK : s*K ≤ min σ (δ*(1/16:ℝ)^2/4) := by
    have H := (le_div_iff₀ hZ).mp hload
    dsimp [K]
    linarith only [H]
  have hsmax := (mul_le_mul_of_nonneg_left hK hs₀)
  rw [mul_one] at hsmax
  apply static_ray_of_pin_trace C hL.continuous hC.2.1 ha hy hs₀ (hsize y ⟨hy,hys.1⟩)
  intro e he V
  let b := capSource (capCompletion (C.scaledFluid y) (2*(1/16)))
    (capCompletion_open (C.scaledFluid_open hL.continuous y) _).measurableSet
  have bB := capSource_range (capCompletion (C.scaledFluid y) (2*(1/16))) (capCompletion_open (C.scaledFluid_open hL.continuous y) _).measurableSet
  let chooseV (t : ℝ) (h : 0 ≤ t) := Classical.choice (exists_diskObstacle (e := e) (Or.inr he.1) (by linarith [he.2]) h b bB)
  let u (t : ℝ) := if t=s then V.value else if h : 0 ≤ t then (chooseV t h).value else 0
  have hsel (t : ℝ) (ht : t ∈ Icc 0 s) : ∃ v : DiskObstacle e t b, u t = v.value := by
    by_cases h : t=s
    · subst t; exact ⟨V,by simp [u]⟩
    · exact ⟨chooseV t ht.1,by simp [u,h,ht.1]⟩
  let J (t : ℝ) := traceMoment (C.cutoffTrace ha y (u t))
  let Θ (t : ℝ) := pinHeight e (1/16) (u t)
  have H := pin_functionals_continuous (ρ := 1/16) he.1 (by linarith [he.2]) ha hs₀
    (G := fun v : ℝ => C.scaledMap y (v:ℂ)) ((C.scaledMap_continuous _).comp Complex.continuous_ofReal)
    (by simp [CornerChart.scaledMap]) hsel
  have H' := boot (K := K) (s := s) (δ := δ) (zero_lt_one.trans_le hK) hs₀ hδ.1
    (hsK.trans (min_le_left ..)) (J := J) (Θ := Θ) H.1 H.2.1 H.2.2.1 H.2.2.2 (by
      intro t ht
      obtain ⟨v,hv⟩ := hsel t ht
      apply integral_nonneg
      intro z
      change 0 ≤ traceCutoff a ha z*u t (C.scaledMap y (z:ℂ))/z^2
      rw [hv]
      exact div_nonneg (mul_nonneg (traceCutoff a ha).nonneg (v.bounds _).1) (sq_nonneg _)) (by
      intro t ht hθ
      obtain ⟨v,hv⟩ := hsel t ht
      have hb (z : ℂ) (hz : e < ‖z‖) (hz' : ‖z‖ < 1/16) : v.value z ≤ δ*‖z‖^2 := by
        have hθ' : pinHeight e (1/16) v.value ≤ δ := by simpa only [Θ,hv] using hθ
        exact (value_le_pinHeight he.1 v.bounds hz hz').trans (mul_le_mul_of_nonneg_right hθ' (sq_nonneg _))
      have ec := lower ⟨hy,hys.2.1⟩ he ht.1 (ht.2.trans (hsmax.trans (hsK.trans (min_le_right ..)))) v hb
      have sq := scalar hy hys.2.2.1 he.1 he.2 ht.1 (sqrt_pos.mpr hδ.1) (by simpa using Real.sqrt_le_sqrt hδ.2) hI
        (hsize y ⟨hy,hys.1⟩) v (by simpa only [sq_sqrt hδ.1.le] using hb) ec
      dsimp only [J] 
      rw [hv]
      exact sq.trans (mul_le_mul_of_nonneg_right hWK (sq_nonneg _))) (by
      intro t ht hθ hj hk
      obtain ⟨v,hv⟩ := hsel t ht
      have H := improve y ⟨hy,hys.2.2.2.1⟩ hI K hK hAK e he t ht.1 v
      simpa only [Θ,hv] using H (by simpa only [Θ,hv] using hθ) (by simpa only [J,hv] using hj) hk)
  simpa [J,u] using H'.1

end Muskat.Proof
