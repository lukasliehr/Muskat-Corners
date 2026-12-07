module

public import Muskat.One.ArcSizes
public import Muskat.One.SampleComparison

@[expose] public section

/-! Scale-relative distortion throughout a closed parameter half-disk. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

theorem half_power_bounds (p : ℝ) :
    ∃ k > 0, ∃ K > 0, ∀ t ∈ Icc (1/2 : ℝ) 1, k ≤ t^p ∧ t^p ≤ K := by
  let I := Icc (1/2 : ℝ) 1
  have hc : ContinuousOn (fun t : ℝ => t^p) I :=
    continuousOn_id.rpow_const (fun t ht => Or.inl (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) ht.1).ne')
  have hn : I.Nonempty := ⟨1,by norm_num [I]⟩
  obtain ⟨t,ht,hm⟩ := isCompact_Icc.exists_isMinOn hn hc
  obtain ⟨u,hu,hM⟩ := isCompact_Icc.exists_isMaxOn hn hc
  have hpos (t : ℝ) (ht : t ∈ I) := Real.rpow_pos_of_pos ((by norm_num : (0:ℝ)<1/2).trans_le ht.1) p
  exact ⟨t^p,hpos _ ht,u^p,hpos _ hu,fun v hv => ⟨hm hv,hM hv⟩⟩

/-- The box derivative bound is uniform at all depths up to the box radius. -/
theorem box_stretch {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ k > 0, ∃ K > 0, ∃ r > 0, ∀ y t : ℝ, 0 < y → y ≤ r → 0 ≤ t → t ≤ y →
      k*C.rayRadius y ≤ y*‖deriv C.F (-(↑(y+t) : ℂ)*Complex.I)‖ ∧
      y*‖deriv C.F (-(↑(y+t) : ℂ)*Complex.I)‖ ≤ K*C.rayRadius y := by
  let b := (arctan mR-arctan mL)/π
  obtain ⟨l,hl,L,hL,r₁,hr₁,hR⟩ := C.rayRadius_comparable hg hs
  obtain ⟨r₂,hr₂,hD⟩ := C.derivative_ray_powers hg hs (ε := 1) zero_lt_one
  obtain ⟨k,hk,_,_,hp⟩ := half_power_bounds (b+1)
  obtain ⟨_,_,K,hK,hq⟩ := half_power_bounds (b-1)
  refine ⟨1/(K*L),by positivity,1/(k*l),by positivity,min r₁ (r₂/2),lt_min hr₁ (half_pos hr₂),?_⟩
  intro y t hy hyr ht hty
  let d (s : ℝ) := ‖deriv C.F (-(s : ℂ)*Complex.I)‖
  have hh := hy.trans_le (le_add_of_nonneg_right ht)
  have hn : 0 < d (y+t) := norm_pos_iff.mpr (fun he =>
    (C.deriv_re (-(↑(y+t) : ℂ)*Complex.I) (by simp; linarith)).ne' (congrArg Complex.re he))
  have hm : y/(y+t) ∈ Icc (1/2 : ℝ) 1 :=
    ⟨(le_div_iff₀ hh).mpr (by linarith), (div_le_one hh).mpr (by linarith)⟩
  have D := hD y (y+t) hy (by linarith) (by linarith [hyr.trans (min_le_right _ _)])
  have H := hR y hy (hyr.trans (min_le_left _ _))
  have Hp := (le_div_iff₀ hn).mp ((hp _ hm).1.trans D.1)
  have Hq := (div_le_iff₀ hn).mp (D.2.trans (hq _ hm).2)
  change k*d (y+t) ≤ d y at Hp
  change d y ≤ K*d (y+t) at Hq
  change l*(y*d y) ≤ _ ∧ _ ≤ L*(y*d y) at H
  change 1/(K*L)*C.rayRadius y ≤ y*d (y+t) ∧ y*d (y+t) ≤ 1/(k*l)*C.rayRadius y
  rw [one_div_mul_eq_div,one_div_mul_eq_div,div_le_iff₀ (by positivity), le_div_iff₀ (by positivity)]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left Hq (mul_nonneg hL.le hy.le), H.2]
  · nlinarith [mul_le_mul_of_nonneg_left Hp (mul_nonneg hl.le hy.le), H.1]

/-- A decaying upper modulus for the ray radius on smaller scales. -/
theorem rayRadius_decay {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ (γ : ℝ), 0 < γ ∧ ∃ K > 0, ∃ r > 0, ∀ v y : ℝ, 0 < v → v ≤ y → y ≤ r →
      C.rayRadius v ≤ K*(v/y)^γ*C.rayRadius y := by
  let α := 1+(arctan mR-arctan mL)/π
  have hα : 0 < α := by
    dsimp [α]; have h : -1 < (arctan mR-arctan mL)/π := (lt_div_iff₀ Real.pi_pos).mpr
          (by linarith [neg_pi_div_two_lt_arctan mR,arctan_lt_pi_div_two mL]); linarith
  obtain ⟨_,_,K,hK,r,hr,H⟩ := C.rayRadius_powers hg hs (half_pos hα)
  refine ⟨α/2,half_pos hα,K,hK,r,hr,?_⟩
  intro v y hv hvy hyr
  have hp : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [(hv.trans_le hvy).ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have hh := (div_le_iff₀ hp).mp (H v y hv hvy hyr).2
  change C.rayRadius v ≤ K*(v/y)^(α-α/2)*C.rayRadius y at hh
  rwa [show α-α/2=α/2 by ring] at hh

/-- Any interior or boundary parameter of norm at most y is mapped inside a
fixed multiple of the ray radius at y. This is uniform under simultaneous chart rescaling. -/
theorem halfDisk_radius_upper {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ K > 0, ∃ r > 0, ∀ y : ℝ, 0 < y → y ≤ r → ∀ z : ℂ, z.im ≤ 0 → ‖z‖ ≤ y →
      ‖C.F z-C.F 0‖ ≤ K*C.rayRadius y := by
  obtain ⟨_,_,K,hK,r₁,hr₁,hbox⟩ := C.box_stretch hg hs
  obtain ⟨γ,hγ,B,hB,r₂,hr₂,hdec⟩ := C.rayRadius_decay hg hs
  let A := 1+(C.slopeBound : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨A*20*π*K+B,by positivity,min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro y hy hyr z hzi hzn
  let t := -z.im
  have ht : 0 ≤ t := neg_nonneg.mpr hzi
  have hty : t ≤ y := ((neg_le_abs _).trans (Complex.abs_im_le_norm z)).trans hzn
  have hx : |z.re| ≤ y := (Complex.abs_re_le_norm z).trans hzn
  have hbox' := (hbox y t hy (hyr.trans (min_le_left _ _)) ht hty).2
  have hR : C.rayRadius t ≤ B*C.rayRadius y := by
    rcases ht.eq_or_lt with h | h
    · rw [← h]; simp [rayRadius,mul_nonneg hB.le (norm_nonneg _)]
    · have hq := hdec t y h hty (hyr.trans (min_le_right _ _))
      have h := Real.rpow_le_one (div_nonneg ht hy.le) ((div_le_one hy).mpr hty) hγ.le
      have hN : 0 ≤ C.rayRadius y := norm_nonneg _
      exact hq.trans (by nlinarith [mul_le_mul_of_nonneg_right h (mul_nonneg hB.le hN)])
  have he : z = ⟨z.re,-t⟩ := Complex.ext rfl (by simp [t])
  let a := min 0 z.re
  let b := max 0 z.re
  have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have hJ : Icc a b ⊆ Icc (-(2*y)) (2*y) := by
    intro x h
    have ha : -(2*y) ≤ a := le_min (by linarith) (by linarith [(abs_le.mp hx).1])
    have hb : b ≤ 2*y := max_le (by linarith) (by linarith [(abs_le.mp hx).2])
    exact ⟨ha.trans h.1,h.2.trans hb⟩
  have hgap : ‖C.F ⟨b,-t⟩-C.F ⟨a,-t⟩‖ ≤ A*20*π*K*C.rayRadius y := by
    have h₀ : (⟨0,-(t+y)⟩ : ℂ) = -(↑(y+t):ℂ)*Complex.I := by apply Complex.ext <;> simp <;> ring
    rcases ht.eq_or_lt with h | h
    · have H := (C.boundary_box_distortion hy hab hJ).1
      have Hb := (hbox y 0 hy (hyr.trans (min_le_left _ _)) le_rfl hy.le).2
      rw [add_zero] at Hb
      have H' := H.trans (show A*20*π*y*‖deriv C.F (-(y:ℂ)*Complex.I)‖ ≤ A*20*π*K*C.rayRadius y by
        nlinarith [mul_le_mul_of_nonneg_left Hb (show 0 ≤ A*20*π by positivity)])
      rw [← h]
      have hm (x : ℝ) : (⟨x,-(0:ℝ)⟩ : ℂ) = (x : ℂ) := by apply Complex.ext <;> simp
      simpa only [hm] using H'
    · have H := (C.horizontal_box_distortion h hy hab hJ).1
      rw [h₀] at H
      exact H.trans (by nlinarith [mul_le_mul_of_nonneg_left hbox' (show 0 ≤ A*20*π by positivity)])
  have hmid : (⟨0,-t⟩ : ℂ) = -(t:ℂ)*Complex.I := by apply Complex.ext <;> simp
  have hgap' : ‖C.F z-C.F (-(t:ℂ)*Complex.I)‖ ≤ A*20*π*K*C.rayRadius y := by
    change ‖C.F z-C.F (-(t:ℂ)*Complex.I)‖ ≤ A*20*π*K*C.rayRadius y
    rcases le_or_gt 0 z.re with hz | hz
    · simpa only [a,b,min_eq_left hz,max_eq_right hz,← he,hmid] using hgap
    · simpa only [a,b,min_eq_right hz.le,max_eq_left hz.le,← he,hmid,norm_sub_rev (C.F (-(t:ℂ)*Complex.I))] using hgap
  have H := norm_sub_le_norm_sub_add_norm_sub (C.F z) (C.F (-(t:ℂ)*Complex.I)) (C.F 0)
  change ‖C.F (-(t:ℂ)*Complex.I)-C.F 0‖ ≤ B*C.rayRadius y at hR
  nlinarith

/-- Radius-one normalization used for comparison on the physical unit circle. -/
def scaledMap (y : ℝ) (z : ℂ) : ℂ := (C.F ((y : ℂ)*z)-C.F 0)/(C.rayRadius y : ℂ)

/-- A single parameter cap radius works for every sufficiently small rescaling,
including the entire real diameter and the two eventual reflected sectors. -/
theorem uniform_chart_images {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ ρ > 0, ∃ a > 0, 4*a < 1 ∧ ∀ {y : ℝ}, 0 < y → y ≤ r →
      ∀ z : ℂ, z.im ≤ 0 → ‖z‖ ≤ 4*a → ‖C.scaledMap y z‖ < ρ := by
  obtain ⟨K,hK,r₁,hr₁,hu⟩ := C.halfDisk_radius_upper hg hs
  obtain ⟨γ,hγ,B,hB,r₂,hr₂,hd⟩ := C.rayRadius_decay hg hs
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro ρ hρ
  have hc : Continuous (fun t : ℝ => K*B*t^γ) :=
    continuous_const.mul (Real.continuous_rpow_const hγ.le)
  have he : K*B*(0:ℝ)^γ < ρ := by simpa [Real.zero_rpow hγ.ne'] using hρ
  obtain ⟨δ,hδ,hnb⟩ := Metric.nhds_basis_ball.mem_iff.mp
    (hc.continuousAt (Iio_mem_nhds he))
  let t := min (δ/2) (1/2)
  have ht : 0 < t := lt_min (half_pos hδ) (by norm_num)
  have ht1 : t < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have htd : t < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hb : K*B*t^γ < ρ := hnb (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs,abs_of_pos ht]))
  refine ⟨t/4,by positivity,by linarith,?_⟩
  intro y hy hyr z hzi hzn
  have hty := mul_pos ht hy
  have hty' : t*y ≤ y := by nlinarith
  have hz : ((y:ℂ)*z).im ≤ 0 := by simp [Complex.mul_im,mul_nonpos_of_nonneg_of_nonpos hy.le hzi]
  have hN : ‖(y:ℂ)*z‖ ≤ t*y := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hy]
    exact (mul_le_mul_of_nonneg_left (show ‖z‖ ≤ t by linarith) hy.le).trans_eq (mul_comm _ _)
  have hh := hu (t*y) hty (hty'.trans (hyr.trans (min_le_left _ _))) ((y:ℂ)*z) hz hN
  have hdd := hd (t*y) y hty hty' (hyr.trans (min_le_right _ _))
  rw [mul_div_cancel_right₀ _ hy.ne'] at hdd
  have hR : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  rw [scaledMap,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,div_lt_iff₀ hR]
  nlinarith [mul_le_mul_of_nonneg_left hdd hK.le,mul_lt_mul_of_pos_right hb hR]

/-- The physical radial size of every point in the closed lower half-plane is
bounded below by the ray radius at the same parameter norm. -/
theorem halfPlane_radius_lower {mL mR H : ℝ} {L : ℝ≥0} (hg : LipschitzWith L g)
    (hb : ∀ x, |g x| ≤ H) (hs : InitialSides g x₀ mL mR) {p : ℂ → ℝ}
    (hp : IsPressure p (below g)) (hP : ∀ z : ℂ, z.im < 0 → p (C.F z) = -z.im) :
    ∃ k > 0, ∃ r > 0, ∀ z : ℂ, z.im ≤ 0 → 0 < ‖z‖ → ‖z‖ ≤ r →
      k*C.rayRadius ‖z‖ ≤ ‖C.F z-C.F 0‖ := by
  obtain ⟨k,hk,_,_,r₁,hr₁,hbox⟩ := C.box_stretch hg.continuous hs
  obtain ⟨γ,hγ,B,hB,r₂,hr₂,hdec⟩ := C.rayRadius_decay hg.continuous hs
  obtain ⟨_,_,P,hPu,r₃,hr₃,hpressure⟩ := C.vertical_ray_pressure hg hb hs hp hP
  obtain ⟨kR,hkR,_,_,r₄,hr₄,hpow⟩ := C.rayRadius_powers hg.continuous hs (ε := 1) zero_lt_one
  let A := 1+(C.slopeBound : ℝ)
  let A₀ := 1+(L : ℝ)
  let c := k/(640*π*A^2)
  have hA : 0 < A := by dsimp [A]; positivity
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hpow0 : Tendsto (fun u : ℝ => B*u^γ) (𝓝 0) (𝓝 0) := by
    simpa [Real.zero_rpow hγ.ne'] using
      (((Real.continuous_rpow_const hγ.le).continuousAt (x := 0)).tendsto.const_mul B)
  obtain ⟨d,hd,hd'⟩ := Metric.nhds_basis_ball.mem_iff.mp (hpow0 (Iio_mem_nhds hc))
  let η := min (d/2) (1/2)
  have hη : 0 < η := lt_min (half_pos hd) (by norm_num)
  have hη1 : η ≤ 1/2 := min_le_right _ _
  have hηd : η < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hηpow : B*η^γ ≤ c := le_of_lt (hd' (mem_ball_zero_iff.mpr (by rwa [Real.norm_eq_abs,abs_of_pos hη])) : B*η^γ < c)
  let β := η/(2*(1+P))
  have hβ : 0 < β := by dsimp [β]; positivity
  have hβ1 : β ≤ 1 := by dsimp [β]; rw [div_le_one (by positivity)]; linarith
  have hβp : P*β < η := by dsimp [β]; rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]; nlinarith [mul_pos hη hPu]
  let α := 1+(arctan mR-arctan mL)/π
  let k₀ := kR*β^(α+1)/(A*A₀)
  have hk₀ : 0 < k₀ := by dsimp [k₀]; positivity
  refine ⟨min c k₀,lt_min hc hk₀,min (min r₁ r₂) (min r₃ r₄),lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄),?_⟩
  intro z hzi hy hyr
  let y := ‖z‖
  change 0 < y at hy
  let t := -z.im
  let N := ‖C.F z-C.F 0‖
  have ht : 0 ≤ t := neg_nonneg.mpr hzi
  have hty : t ≤ y := (neg_le_abs _).trans (Complex.abs_im_le_norm z)
  have hr' : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (C.F.injective.ne
    (by simp [hy.ne'] : -(y : ℂ)*Complex.I ≠ 0)))
  have hr1 := (hyr.trans (min_le_left _ _)).trans (min_le_left _ _)
  have hr2 := (hyr.trans (min_le_left _ _)).trans (min_le_right _ _)
  have hr3 := (hyr.trans (min_le_right _ _)).trans (min_le_left _ _)
  have hr4 := (hyr.trans (min_le_right _ _)).trans (min_le_right _ _)
  by_cases hsh : t ≤ η*y
  · apply (mul_le_mul_of_nonneg_right (min_le_left c k₀) hr'.le).trans
    have hu : C.rayRadius t ≤ c*C.rayRadius y := by
      rcases ht.eq_or_lt with h | h
      · rw [← h,show C.rayRadius 0 = 0 by simp [rayRadius]]; exact mul_nonneg hc.le hr'.le
      · have htY := hdec t y h hty hr2
        have hP' := Real.rpow_le_rpow (div_nonneg ht hy.le) ((div_le_iff₀ hy).mpr hsh) hγ.le
        nlinarith [mul_le_mul_of_nonneg_left hP' (mul_nonneg hB.le hr'.le),
          mul_le_mul_of_nonneg_right hηpow hr'.le]
    have hx : y/2 ≤ |z.re| := by
      have hh := Complex.norm_le_abs_re_add_abs_im z
      rw [abs_of_nonpos hzi] at hh
      change y ≤ |z.re|+t at hh
      linarith [mul_le_mul_of_nonneg_right hη1 hy.le]
    let a := min 0 z.re
    let b := max 0 z.re
    have hab : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
    have hJ : Icc a b ⊆ Icc (-(2*y)) (2*y) := by
      have hh := abs_le.mp (Complex.abs_re_le_norm z)
      intro u hu
      exact ⟨(le_min (by linarith) (by dsimp [y]; linarith [hh.1])).trans hu.1,
        hu.2.trans (max_le (by linarith) (by dsimp [y]; linarith [hh.2]))⟩
    let Z (x : ℝ) : ℂ := ⟨x,-t⟩
    let D := ‖deriv C.F (-(↑(y+t):ℂ)*Complex.I)‖
    have hhor : (b-a)^2 * D ≤ (80*π*A^2)*y*((C.F (Z b)).re-(C.F (Z a)).re) := by
      rcases ht.eq_or_lt with h | h
      · have H := (C.boundary_box_distortion hy hab hJ).2
        dsimp only [Z,D]
        rw [← h,add_zero,neg_zero]
        exact H
      · have H := (C.horizontal_box_distortion h hy hab hJ).2
        have H' : (⟨0,-(t+y)⟩ : ℂ) = -(↑(y+t):ℂ)*Complex.I := by apply Complex.ext <;> simp <;> ring
        rwa [H'] at H
    have hba : b-a = |z.re| := by
      dsimp [a,b]; rcases le_or_gt 0 z.re with h | h
      · rw [max_eq_right h,min_eq_left h,sub_zero,abs_of_nonneg h]
      · rw [max_eq_left h.le,min_eq_right h.le,zero_sub,abs_of_neg h]
    have hZ : Z z.re = z := Complex.ext rfl (by simp [Z,t])
    have hmid : Z 0 = -(t:ℂ)*Complex.I := by apply Complex.ext <;> simp [Z]
    have hdiff : (C.F (Z b)).re - (C.F (Z a)).re ≤ N+C.rayRadius t := by
      have hh : ‖C.F z-C.F (Z 0)‖ ≤ N+C.rayRadius t := by
        have H := norm_sub_le_norm_sub_add_norm_sub (C.F z) (C.F 0) (C.F (Z 0))
        simpa only [hmid,norm_sub_rev (C.F 0),N,rayRadius] using H
      rcases le_or_gt 0 z.re with h | h
      · simp only [a,b,min_eq_left h,max_eq_right h,hZ]
        exact ((le_abs_self (C.F z-C.F (Z 0)).re).trans (Complex.abs_re_le_norm _)).trans hh
      · simp only [a,b,min_eq_right h.le,max_eq_left h.le,hZ]
        have HR := (le_abs_self (C.F (Z 0)-C.F z).re).trans (Complex.abs_re_le_norm _)
        rw [norm_sub_rev] at HR; exact HR.trans hh
    rw [hba] at hhor
    have hD₀ : 0 ≤ D := norm_nonneg _
    have hD := (hbox y t hy hr1 ht hty).1
    change k*C.rayRadius y ≤ y*D at hD
    have hsq := (sq_le_sq₀ (half_pos hy).le (abs_nonneg _)).mpr hx
    have H₁ := (mul_le_mul_of_nonneg_right hsq hD₀).trans (hhor.trans (mul_le_mul_of_nonneg_left hdiff (by positivity)))
    have HH : k*C.rayRadius y ≤ 320*π*A^2*(N+C.rayRadius t) := hD.trans
      (le_of_mul_le_mul_left (a := y) (by nlinarith only [H₁]) hy)
    have he : c*(640*π*A^2) = k := div_mul_cancel₀ _ (by positivity)
    apply le_of_mul_le_mul_left (a := 320*π*A^2) _ (by positivity)
    nlinarith only [HH,mul_le_mul_of_nonneg_left hu (show 0 ≤ 320*π*A^2 by positivity),
      congrArg (fun w : ℝ => w*C.rayRadius y) he]
  · apply (mul_le_mul_of_nonneg_right (min_le_right c k₀) hr'.le).trans
    have hzt : 0 < t := (mul_pos hη hy).trans (lt_of_not_ge hsh)
    have hby := mul_pos hβ hy
    have hby' : β*y ≤ y := by nlinarith [mul_le_mul_of_nonneg_right hβ1 hy.le]
    let c₀ := apex g x₀
    let v := C.rayDepth (β*y)
    have hq := (hpressure (β*y) hby (hby'.trans hr3)).2
    have hpt : p (C.F z) = t := hP z (neg_pos.mp hzt)
    have hd : v ≤ A₀*N := by
      by_contra! h
      let e := C.F z-sample c₀ v
      have hre : |(C.F z).re-c₀.re| ≤ N := by
        simpa only [N,C.tip,Complex.sub_re,c₀] using (Complex.abs_re_le_norm (C.F z-C.F 0))
      have him : -(C.F z).im+c₀.im ≤ N := by
        have H := (neg_abs_le (C.F z-C.F 0).im)
        have H' := Complex.abs_im_le_norm (C.F z-C.F 0)
        simp only [Complex.sub_im,C.tip] at H H'
        dsimp [N]; rw [C.tip]; dsimp [c₀]; linarith
      have hcone : L*|e.re| ≤ e.im := by
        simp only [e,sample,Complex.sub_re,Complex.mul_I_re,Complex.ofReal_im,neg_zero,sub_zero,
          Complex.sub_im,Complex.mul_I_im,Complex.ofReal_re]
        dsimp [A₀] at h
        linarith [mul_le_mul_of_nonneg_left hre L.coe_nonneg]
      have HH := pressure_cone_antitone hg (fun x => (abs_le.mp (hb x)).2) hp e hcone (sample c₀ v)
      simp only [e,add_sub_cancel] at HH
      change p (C.F z) ≤ p (sample c₀ v) at HH
      rw [hpt] at HH
      change p (sample c₀ v) ≤ P*(β*y) at hq
      nlinarith [mul_lt_mul_of_pos_right hβp hy]
    have hrad := (C.rayRadius_bounds hby).2
    have hcmp := (hpow (β*y) y hby hby' hr4).1
    rw [mul_div_cancel_right₀ _ hy.ne',le_div_iff₀ hr'] at hcmp
    change kR*β^(α+1)*C.rayRadius y ≤ _ at hcmp
    change C.rayRadius (β*y) ≤ A*v at hrad
    change k₀*C.rayRadius y ≤ N
    dsimp [k₀]; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hd hA.le]

end Muskat.Proof.CornerChart
