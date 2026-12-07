module

public import Muskat.One.BoundaryArcs
public import Muskat.One.ChartCollar
public import Muskat.One.TraceWeights
public import Muskat.One.ScalePrimitive
public import Muskat.Analysis.Scale

@[expose] public section

/-! # Scale-uniform chart comparisons for recovery of the pinned height -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped NNReal ENNReal Topology

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def scaledRadius (y u : ℝ) : ℝ := C.rayRadius (y*u)/C.rayRadius y

theorem scaledMap_norm {y : ℝ} (hy : 0 < y) (z : ℂ) : ‖C.scaledMap y z‖ = ‖C.F ((y:ℂ)*z)-C.F 0‖/C.rayRadius y := by
  simp [scaledMap,abs_of_pos (C.rayRadius_positive hy)]

theorem scaledMap_zero (y : ℝ) : C.scaledMap y 0 = 0 := by simp [scaledMap]

theorem scaledMap_ne_zero {y : ℝ} (hy : 0 < y) {z : ℂ} (hz : z ≠ 0) : C.scaledMap y z ≠ 0 := by
  apply div_ne_zero (sub_ne_zero.mpr (C.F.injective.ne (mul_ne_zero (by exact_mod_cast hy.ne') hz)))
  exact_mod_cast (C.rayRadius_positive hy).ne'

theorem scaledMap_bijOn {S : Muskat.OneFluid} {C : CornerChart (S.f 0) x₀} (hC : IsPressureCoordinate S x₀ C.F)
    {y : ℝ} (hy : 0 < y) : BijOn (C.scaledMap y) {w : ℂ | w.im < 0}
      (below (rescaleGraph (S.f 0) (apex (S.f 0) x₀) (C.rayRadius y))) := by
  let r := C.rayRadius y
  have hr : 0 < r := C.rayRadius_positive hy
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hyc : (y:ℂ) ≠ 0 := by exact_mod_cast hy.ne'
  have he (z : ℂ) : scalePoint (C.F 0) r (C.scaledMap y z) = C.F ((y:ℂ)*z) := by
    change C.F 0 + r • ((C.F ((y:ℂ)*z)-C.F 0)/(r:ℂ)) = _
    rw [Complex.real_smul,mul_div_cancel₀ _ hrc,add_sub_cancel]
  refine ⟨fun z hz => ?_,fun u _ v _ h => ?_,fun w hw => ?_⟩
  · apply (below_rescaleGraph _ hr _).mpr
    rw [← C.tip,he]
    exact hC.2.1.mapsTo (by simpa [Complex.mul_im] using mul_neg_of_pos_of_neg hy (show z.im < 0 from hz))
  · change (C.F ((y:ℂ)*u)-C.F 0)/(r:ℂ) = (C.F ((y:ℂ)*v)-C.F 0)/(r:ℂ) at h
    exact mul_left_cancel₀ hyc (C.F.injective (sub_left_inj.mp ((div_left_inj' hrc).mp h)))
  · have H := (below_rescaleGraph _ hr _).mp hw
    rw [← C.tip] at H
    obtain ⟨q,hq,hq'⟩ := hC.2.1.surjOn H
    refine ⟨q/(y:ℂ),?_,?_⟩
    · change (q/(y:ℂ)).im < 0
      rw [Complex.div_ofReal_im]; exact div_neg_of_neg_of_pos hq hy
    · change (C.F ((y:ℂ)*(q/(y:ℂ)))-C.F 0)/(r:ℂ) = w
      rw [mul_div_cancel₀ _ hyc,hq']
      simp [scalePoint,Complex.real_smul,hrc]

/-- The boundary values of the scaled map cover precisely the scaled graph. -/
theorem scaledMap_boundary {S : Muskat.OneFluid} {C : CornerChart (S.f 0) x₀} (hC : IsPressureCoordinate S x₀ C.F)
    {y : ℝ} (hy : 0 < y) {w : ℂ} (hw : w.im = rescaleGraph (S.f 0) (apex (S.f 0) x₀) (C.rayRadius y) w.re) :
    ∃ u : ℝ, C.scaledMap y u = w := by
  let r := C.rayRadius y
  let c := apex (S.f 0) x₀
  let z := scalePoint c r w
  have hg := S.lipschitz.choose_spec.continuous
  have hr : 0 < r := C.rayRadius_positive hy
  have hrc : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hze : z.im = S.f 0 z.re := by
    change w.im = (_-c.im)/r at hw
    have H := (eq_div_iff hr.ne').mp hw
    simpa [scalePoint,z,Complex.smul_re,Complex.smul_im,smul_eq_mul] using (show c.im+r*w.im = S.f 0 (c.re+r*w.re) by linarith)
  have H : z ∈ frontier (below (S.f 0)) := frontier_below hg ▸ hze
  have hset : C.F '' {w : ℂ | w.im < 0} = below (S.f 0) := hC.2.1.image_eq
  rw [← hset,← C.F.image_frontier] at H
  obtain ⟨q,hq,heq⟩ := H
  change q ∈ frontier (below (fun _ => 0)) at hq
  rw [frontier_below continuous_const] at hq
  have hre : (q.re : ℂ) = q := by apply Complex.ext <;> simp [show q.im=0 from hq]
  refine ⟨q.re/y,?_⟩
  change (C.F ((y:ℂ)*(↑(q.re/y):ℂ))-C.F 0)/(r:ℂ) = w
  rw [Complex.ofReal_div,mul_div_cancel₀ _ (by exact_mod_cast hy.ne'),hre,heq,C.tip]
  simp [z,scalePoint,c,Complex.real_smul,hrc]

/-- Upper control of all boundary points in the Poisson near part by the physical
size of the interior evaluation point. -/
theorem scaled_near_ratio {S : Muskat.OneFluid} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ k > 0, ∃ M > 0, ∃ Y > 0, ∀ {y : ℝ}, 0 < y → y ≤ Y → ∀ {z : ℂ}, z.im ≤ 0 →
      0 < ‖z‖ → ‖z‖ ≤ 1/2 → k*C.scaledRadius y ‖z‖ ≤ ‖C.scaledMap y z‖ ∧
      ∀ u : ℝ, |u| ≤ 2*‖z‖ → ‖C.scaledMap y u‖ ≤ M*‖C.scaledMap y z‖ := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨k,hk,r1,hr1,hl⟩ := C.halfPlane_radius_lower hL hH hs (S.pressure 0 le_rfl) hC.2.2.2.2
  obtain ⟨M,hM,r2,hr2,hu⟩ := C.halfDisk_radius_upper hL.continuous hs
  obtain ⟨b,hb,_,_,r3,hr3,hpow⟩ := C.rayRadius_powers hL.continuous hs (ε := 1) zero_lt_one
  let α := 1+(arctan mR-arctan mL)/π
  let B := b*(1/2:ℝ)^(α+1)
  have hB : 0 < B := mul_pos hb (Real.rpow_pos_of_pos (by norm_num) _)
  refine ⟨k,hk,M/(B*k),by positivity,min r1 (min r2 r3),lt_min hr1 (lt_min hr2 hr3),?_⟩
  intro y hy hyr z hz hzn hzs
  let q := y*‖z‖
  have hq : 0 < q := mul_pos hy hzn
  have hqy : 2*q ≤ y := by dsimp [q]; nlinarith [mul_le_mul_of_nonneg_left hzs hy.le]
  have hz' : ((y:ℂ)*z).im ≤ 0 := by simpa [Complex.mul_im] using mul_nonpos_of_nonneg_of_nonpos hy.le hz
  have hn : ‖(y:ℂ)*z‖ = q := by simp [q,abs_of_pos hy]
  have hhalf := hl ((y:ℂ)*z) hz' (hn ▸ hq) (by rw [hn]; linarith [hyr.trans (min_le_left _ _)])
  rw [hn] at hhalf
  have hLo : k*C.scaledRadius y ‖z‖ ≤ ‖C.scaledMap y z‖ := by
    rw [C.scaledMap_norm hy,scaledRadius,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hhalf (C.rayRadius_positive hy).le
  refine ⟨hLo,fun u hu' => ?_⟩
  have H := hu (2*q) (by positivity) (hqy.trans (hyr.trans ((min_le_right _ _).trans (min_le_left _ _)))) ((y:ℂ)*(u:ℂ)) (by simp [Complex.mul_im])
    (by simpa [abs_of_pos hy, q] using (show y*|u| ≤ 2*(y*‖z‖) by nlinarith [mul_le_mul_of_nonneg_left hu' hy.le]))
  have Hp := (le_div_iff₀ (C.rayRadius_positive (by positivity : 0 < 2*q))).mp (hpow q (2*q) hq (by linarith) (hqy.trans (hyr.trans ((min_le_right _ _).trans (min_le_right _ _))))).1
  change b*(q/(2*q))^(α+1)*C.rayRadius (2*q) ≤ C.rayRadius q at Hp
  rw [show q/(2*q)=1/2 by field_simp [hq.ne']] at Hp
  change B*C.rayRadius (2*q) ≤ _ at Hp
  have heav : ‖C.F ((y:ℂ)*(u:ℂ))-C.F 0‖ ≤ M/(B*k)*‖C.F ((y:ℂ)*z)-C.F 0‖ := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (mul_pos hB hk)]
    nlinarith only [mul_le_mul_of_nonneg_right H (mul_nonneg hB.le hk.le),mul_le_mul_of_nonneg_left Hp (mul_nonneg hM.le hk.le),mul_le_mul_of_nonneg_left hhalf hM.le]
  rw [C.scaledMap_norm hy,C.scaledMap_norm hy,← mul_div_assoc]
  exact div_le_div_of_nonneg_right heav (C.rayRadius_positive hy).le

/-- The squared displacement relative to the physical radius is controlled by
the relative length of the parameter interval on either flank. -/
theorem relative_boundary_increment {S : Muskat.OneFluid} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ B > 0, ∃ Y > 0, ∀ {u v : ℝ}, 0 < |u| → |u| ≤ Y → v ∈ Icc u (u+|u|/2) →
      dist (C.F v) (C.F u)^2 ≤ B*((v-u)/|u|)*‖C.F u-C.F 0‖^2 := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨k,hk,r1,hr1,hlo⟩ := C.halfPlane_radius_lower hL hH hs (S.pressure 0 le_rfl) hC.2.2.2.2
  obtain ⟨K,hK,_,_,r2,hr2,hpow⟩ := C.boundary_increment_bounds hL.continuous hs
  obtain ⟨γ,hγ,T,hT,r3,hr3,hdec⟩ := C.rayRadius_decay hL.continuous hs
  let A := (L:ℝ)+1
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨2*A^2*K*(T/k)^2,by positivity,min r1 (min r2 r3),lt_min hr1 (lt_min hr2 hr3),?_⟩
  intro u v hdu hy hv
  rcases hv.1.eq_or_lt with rfl | huv
  · simp
  let d := |u|
  let r := if 0 ≤ u then d else d/2
  have hr : 0 < r := by dsimp [r]; split <;> first | exact hdu | exact half_pos hdu
  have hr₁ : r ≤ d := by dsimp [r]; split <;> first | exact le_rfl | exact half_le_self hdu.le
  have hr₂ : d ≤ 2*r := by dsimp [r]; split <;> linarith
  have hsh : Icc u v ⊆ shell r := by
    intro w hw
    by_cases h : 0 ≤ u
    · have h' := (abs_of_nonneg h : |u| = u)
      simp only [r,if_pos h,d,h',shell,mem_inter_iff,mem_Icc,mem_setOf_eq,abs_of_nonneg (h.trans hw.1)]
      exact ⟨⟨by linarith [hw.1],by linarith [hv.2,hw.2]⟩,hw.1⟩
    · have h' := abs_of_neg (lt_of_not_ge h)
      have hn : w ≤ 0 := by linarith [hv.2,hw.2]
      simp only [r,if_neg h,d,h',shell,mem_inter_iff,mem_Icc,mem_setOf_eq,abs_of_nonpos hn]
      exact ⟨⟨by linarith [hw.1],by linarith [hw.2,hv.2]⟩,by linarith [hw.2,hv.2]⟩
  have h₁ := (hpow hr (hr₁.trans (hy.trans ((min_le_right _ _).trans (min_le_left _ _)))) huv hsh).1
  let D := (C.F v).re - (C.F u).re
  change D^2 ≤ (v-u)*(K*C.rayRadius r^2/r) at h₁
  have H := hdec r d hr hr₁ (hy.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hγ' := Real.rpow_le_one (div_nonneg hr.le hdu.le) ((div_le_one hdu).mpr hr₁) hγ.le
  have h₂ : C.rayRadius r ≤ T*C.rayRadius d := H.trans (by nlinarith [mul_le_mul_of_nonneg_left hγ' (mul_nonneg hT.le (C.rayRadius_positive hdu).le)])
  have h₃ := hlo (u:ℂ) (by simp) (by simpa using hdu) (by simpa using hy.trans (min_le_left _ _))
  change _ ≤ ‖C.F u-C.F 0‖ at h₃
  rw [Complex.norm_real,Real.norm_eq_abs] at h₃
  have hrr : C.rayRadius r ≤ T/k*‖C.F u-C.F 0‖ := by rw [div_mul_eq_mul_div,le_div_iff₀ hk]; nlinarith [mul_le_mul_of_nonneg_left h₃ hT.le,mul_le_mul_of_nonneg_right h₂ hk.le]
  have h₄ := hL.dist_le_mul (C.F v).re (C.F u).re
  rw [← C.real_boundary v,← C.real_boundary u,Real.dist_eq,Real.dist_eq] at h₄
  have h₅ := Complex.norm_le_abs_re_add_abs_im (C.F v-C.F u)
  rw [Complex.sub_re,Complex.sub_im] at h₅
  have hdist : dist (C.F v) (C.F u) ≤ A*|D| := by rw [dist_eq_norm]; dsimp [A,D]; linarith
  have hdiv : (v-u)/r ≤ 2*((v-u)/d) := by rw [← mul_div_assoc]; apply (div_le_div_iff₀ hr hdu).mpr; nlinarith [mul_le_mul_of_nonneg_left hr₂ (sub_nonneg.mpr huv.le)]
  calc
    _ ≤ (A*|D|)^2 := (sq_le_sq₀ dist_nonneg (by positivity)).mpr hdist
    _ = A^2*D^2 := by rw [mul_pow,sq_abs]
    _ ≤ A^2*((v-u)*(K*C.rayRadius r^2/r)) := mul_le_mul_of_nonneg_left h₁ (sq_nonneg _)
    _ = (A^2*K)*((v-u)/r)*C.rayRadius r^2 := by ring
    _ ≤ (A^2*K)*(2*((v-u)/d))*(T/k*‖C.F u-C.F 0‖ )^2 := by gcongr; exact (C.rayRadius_positive hr).le
    _ = _ := by dsimp [d]; ring

theorem scaled_boundary_increment {S : Muskat.OneFluid} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ B > 0, ∃ Y > 0, ∀ {y u v : ℝ}, 0 < y → y ≤ Y → 0 < |u| → |u| ≤ 1 → v ∈ Icc u (u+|u|/2) →
      dist (C.scaledMap y v) (C.scaledMap y u)^2 ≤ B*((v-u)/|u|)*‖C.scaledMap y u‖^2 := by
  obtain ⟨B,hB,Y,hY,H⟩ := C.relative_boundary_increment hC hs
  refine ⟨B,hB,Y,hY,?_⟩
  intro y u v hy hyY hu hu' hv
  have he : |y*u| = y*|u| := by rw [abs_mul,abs_of_pos hy]
  have H' := H (u := y*u) (v := y*v) (he ▸ mul_pos hy hu) (by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hu' hy.le])
    (show y*v ∈ Icc (y*u) (y*u+|y*u|/2) from ⟨mul_le_mul_of_nonneg_left hv.1 hy.le,by rw [he]; nlinarith [mul_le_mul_of_nonneg_left hv.2 hy.le]⟩)
  rw [he,← mul_sub,mul_div_mul_left _ _ hy.ne'] at H'
  simp only [scaledMap,dist_eq_norm,← sub_div,sub_sub_sub_cancel_right,norm_div,← Complex.ofReal_mul,div_pow]
  rw [← mul_div_assoc]
  rw [dist_eq_norm] at H'
  exact div_le_div_of_nonneg_right H' (sq_nonneg _)

/-- The portion outside a fixed inner semicircle remains in a physical annulus.
The estimate also covers parameters outside the original local chart box by
continuity of the inverse homeomorphism. -/
theorem scaled_outer_clearance {S : Muskat.OneFluid} (C : CornerChart (S.f 0) x₀)
    (hC : IsPressureCoordinate S x₀ C.F) {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR)
    {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1) : ∃ η > 0, ∃ Y > 0, ∀ {y : ℝ}, 0 < y → y ≤ Y →
      ∀ z : ℂ, z.im ≤ 0 → a ≤ ‖z‖ → η ≤ ‖C.scaledMap y z‖ := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨H,hH⟩ := S.bounded
  obtain ⟨k,hk,r1,hr1,hlo⟩ := C.halfPlane_radius_lower hL hH hs (S.pressure 0 le_rfl) hC.2.2.2.2
  obtain ⟨γ,hγ,B,hB,r2,hr2,hdec⟩ := C.rayRadius_decay hL.continuous hs
  obtain ⟨b,hb,_,_,r3,hr3,hpow⟩ := C.rayRadius_powers hL.continuous hs (ε := 1) zero_lt_one
  let r := min r1 r2
  have hr : 0 < r := lt_min hr1 hr2
  have hinv := C.F.symm.continuous.continuousAt (x := C.F 0)
  obtain ⟨d,hd,hδ⟩ := Metric.continuousAt_iff.mp hinv r hr
  have hrad0 : ContinuousAt C.rayRadius 0 := by unfold rayRadius; fun_prop
  have hrad : ∀ᶠ y in 𝓝 (0:ℝ), C.rayRadius y < 1 := hrad0.eventually_lt_const (by simp [rayRadius])
  obtain ⟨R,hR,HR⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hrad
  let α := 1+(arctan mR-arctan mL)/π
  let c := k*b*a^(α+1)/B
  have hc : 0 < c := by dsimp [c]; positivity
  refine ⟨min c d,lt_min hc hd,min R r3,lt_min hR hr3,?_⟩
  intro y hy hyr z hz hza
  let w := (y:ℂ)*z
  have hw : w.im ≤ 0 := by simp [w,Complex.mul_im,mul_nonpos_of_nonneg_of_nonpos hy.le hz]
  have he : ‖w‖ = y*‖z‖ := by simp [w,abs_of_pos hy]
  have h₀ : 0 < y*a := mul_pos hy ha
  have h₁ : y*a ≤ ‖w‖ := he ▸ mul_le_mul_of_nonneg_left hza hy.le
  have h₂ : y*a ≤ y := by nlinarith [mul_le_mul_of_nonneg_left ha1 hy.le]
  rw [C.scaledMap_norm hy]
  change _ ≤ ‖C.F w-C.F 0‖/C.rayRadius y
  rcases le_or_gt ‖w‖ r with hnear | hfar
  · apply (min_le_left ..).trans
    apply (le_div_iff₀ (C.rayRadius_positive hy)).mpr
    have H₁ := hlo w hw (h₀.trans_le h₁) (hnear.trans (min_le_left _ _))
    have H₂ := hdec (y*a) ‖w‖ h₀ h₁ (hnear.trans (min_le_right _ _))
    have hp : (y*a/‖w‖)^γ ≤ 1 := Real.rpow_le_one (div_nonneg h₀.le (norm_nonneg _)) ((div_le_one (h₀.trans_le h₁)).mpr h₁) hγ.le
    have H₃ : C.rayRadius (y*a) ≤ B*C.rayRadius ‖w‖ := H₂.trans (by nlinarith [mul_le_mul_of_nonneg_left hp (mul_nonneg hB.le (C.rayRadius_positive (h₀.trans_le h₁)).le)])
    have H₄ := (le_div_iff₀ (C.rayRadius_positive hy)).mp (hpow (y*a) y h₀ h₂ (hyr.trans (min_le_right ..))).1
    rw [mul_div_cancel_left₀ _ hy.ne'] at H₄
    change b*a^(α+1)*C.rayRadius y ≤ _ at H₄
    dsimp [c]; rw [div_mul_eq_mul_div,div_le_iff₀ hB]
    nlinarith only [mul_le_mul_of_nonneg_right H₁ hB.le,mul_le_mul_of_nonneg_right H₃ hk.le,mul_le_mul_of_nonneg_left H₄ hk.le]
  · apply (min_le_right ..).trans
    apply (le_div_iff₀ (C.rayRadius_positive hy)).mpr
    have hR1 := HR (show y ∈ closedBall (0:ℝ) R by rw [mem_closedBall_zero_iff,Real.norm_eq_abs,abs_of_pos hy]; exact hyr.trans (min_le_left ..))
    have hδ' : d ≤ ‖C.F w-C.F 0‖ := by
      by_contra! h
      have H' := hδ (x := C.F w) (show dist (C.F w) (C.F 0) < d by rwa [dist_eq_norm])
      simpa using hfar.not_gt (by simpa using H')
    exact (by nlinarith [mul_le_mul_of_nonneg_left (le_of_lt (show C.rayRadius y < 1 from hR1)) hd.le] : d*C.rayRadius y ≤ d).trans hδ'

/-- The scale-normalized radial budget follows from the actual ray integral. -/
theorem scaled_radial_budget {S : Muskat.OneFluid} (C : CornerChart (S.f 0) x₀)
    {mL mR : ℝ} (hs : InitialSides (S.f 0) x₀ mL mR) :
    ∃ B > 0, ∃ Y > 0, ∀ {y : ℝ}, 0 < y → y ≤ Y → scaleIntegral C.F (apex (S.f 0) x₀) (2*y) < ⊤ →
      ∀ v ∈ Ioc (0:ℝ) 1, v ≤ (B*C.rayRadius y^2/y*(scaleIntegral C.F (apex (S.f 0) x₀) (2*y)).toReal)*C.scaledRadius y v^2 := by
  obtain ⟨L,hL⟩ := S.lipschitz
  obtain ⟨B,hB,R,hR,H⟩ := C.radial_sup_le_integral hL.continuous hs
  refine ⟨B,hB,R/2,half_pos hR,?_⟩
  intro y hy hyr hfin v hv
  have h := H (mul_pos hy hv.1) (show y*v ≤ 2*y by nlinarith [mul_le_mul_of_nonneg_left hv.2 hy.le]) (by linarith : 2*y ≤ R)
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne) h
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg hy.le hv.1.le) (sq_nonneg _)),ENNReal.toReal_mul,ENNReal.toReal_ofReal hB.le] at hh
  have hR' := C.rayRadius_positive (mul_pos hy hv.1)
  have hR'' := C.rayRadius_positive hy
  have hi := (div_le_iff₀ (sq_pos_of_pos hR')).mp hh
  dsimp [scaledRadius]
  field_simp [hy.ne',hR''.ne']
  simpa [mul_comm,mul_left_comm,mul_assoc] using hi

end Muskat.Proof.CornerChart
