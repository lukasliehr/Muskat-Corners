module

public import Muskat.One.BoundaryArcs

@[expose] public section

/-! Local Hölder control of angular boundary data on each smooth flank. -/

noncomputable section
open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal

namespace Muskat.Proof.CornerChart

variable {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀)

def boundaryAbscissa (u : ℝ) := (C.F (u:ℂ)).re
def boundaryAngle (u : ℝ) := arctan (deriv g (C.boundaryAbscissa u))

theorem boundary_local_holder {mL mR : ℝ} (hg : Continuous g) (hs : InitialSides g x₀ mL mR) :
    ∃ r > 0, ∀ {a : ℝ}, 0 < |a| → |a| ≤ r → ∃ d > 0, ∃ K > 0,
      ∀ x ∈ Icc (a-d) (a+d), ∀ z ∈ Icc (a-d) (a+d),
        |C.boundaryAbscissa x-C.boundaryAbscissa z| ≤ K*√|x-z| := by
  obtain ⟨K,hK,_,_,r,hr,hbd⟩ := C.boundary_increment_bounds hg hs
  refine ⟨r,hr,?_⟩
  intro a ha har
  let d := |a|/8
  let y := 3*|a|/4
  have hd : 0 < d := by dsimp [d]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hyr : y ≤ r := by dsimp [y]; linarith
  let I := Icc (a-d) (a+d)
  have hI : I ⊆ shell y := by
    intro x hx
    have H : |x-a| ≤ d := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have Hu := abs_sub_abs_le_abs_sub x a
    have Hl := abs_sub_abs_le_abs_sub a x
    rw [abs_sub_comm a x] at Hl
    have hh : |x| ≤ 2*y := by dsimp [y]; dsimp [d] at H; linarith
    refine ⟨abs_le.mp hh,?_⟩
    dsimp [y]; dsimp [d] at H; linarith
  let M := K*C.rayRadius y^2/y
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨d,hd,√M+1,by positivity,?_⟩
  intro x hx z hz
  have H (u v : ℝ) (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) :
      |C.boundaryAbscissa v-C.boundaryAbscissa u| ≤ (√M+1)*√|v-u| := by
    have h := (hbd hy hyr huv ((Icc_subset_Icc hu.1 hv.2).trans hI)).1
    change (C.boundaryAbscissa v-C.boundaryAbscissa u)^2 ≤ (v-u)*M at h
    have hsq := Real.le_sqrt_of_sq_le h
    rw [Real.sqrt_mul (sub_pos.mpr huv).le] at hsq
    rw [abs_of_nonneg (show 0 ≤ C.boundaryAbscissa v-C.boundaryAbscissa u from sub_nonneg.mpr (C.boundary_strictMono huv).le),abs_of_pos (sub_pos.mpr huv)]
    nlinarith [Real.sqrt_nonneg (v-u)]
  rcases lt_trichotomy x z with h | rfl | h
  · rw [abs_sub_comm,abs_sub_comm x z]; exact H x z hx hz h
  · simp
  · exact H z x hz hx h

/-- Uniform local bounds for the secant angles and tangent angles in the real
chart parameter around a fixed smooth point. -/
theorem local_chord_angles {a : ℝ} (hg : Continuous g)
    (hreg : ContDiffAt ℝ 2 g (C.boundaryAbscissa a))
    (hhold : ∃ d > 0, ∃ K > 0, ∀ x ∈ Icc (a-d) (a+d), ∀ z ∈ Icc (a-d) (a+d),
      |C.boundaryAbscissa x-C.boundaryAbscissa z| ≤ K*√|x-z|) :
    ∃ d > 0, ∃ K > 0, ∀ x : ℝ, |x-a| ≤ d →
      (∀ w : ℝ, |w-a| ≤ d → |C.boundaryAngle w-C.boundaryAngle x| ≤ K*√|w-x|) ∧
      ∀ R > 0, R ≤ d → ∀ u : ℝ, |u-x| ≤ R → ∀ h > 0, h ≤ R →
        |(C.chord h (u : ℂ)).arg-C.boundaryAngle x| ≤ K*√R := by
  let X := C.boundaryAbscissa
  let A (t : ℝ) := arctan (deriv g t)
  have hA : ContDiffAt ℝ 1 A (X a) := Real.contDiff_arctan.contDiffAt.comp _
    (hreg.derivWithin (by norm_num))
  obtain ⟨L,V,hV,hLip⟩ := hA.exists_lipschitzOnWith
  obtain ⟨r,hr,hrV⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (inter_mem hV (hreg.eventually (by norm_num)))
  obtain ⟨e,he,K,hK,hE⟩ := hhold
  have hX : Continuous X := Complex.continuous_re.comp (C.F.continuous.comp Complex.continuous_ofReal)
  obtain ⟨d,hd,hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hX.continuousAt (ball_mem_nhds (X a) hr))
  let η := min d e /4
  have hη : 0 < η := by dsimp [η]; positivity
  have hηd : 4*η ≤ d := by dsimp [η]; linarith [min_le_left d e]
  have hηe : 4*η ≤ e := by dsimp [η]; linarith [min_le_right d e]
  have inV (w : ℝ) (hw : |w-a| ≤ 4*η) : X w ∈ ball (X a) r :=
    hδ (mem_closedBall.mpr (by rw [Real.dist_eq]; linarith))
  have inI (w : ℝ) (hw : |w-a| ≤ 4*η) : w ∈ Icc (a-e) (a+e) := ⟨by linarith [(abs_le.mp hw).1], by linarith [(abs_le.mp hw).2]⟩
  let B := (L+1:ℝ)*K*2
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨η,hη,B,hB,?_⟩
  intro x hx
  have hx' : |x-a| ≤ 4*η := by linarith
  have hxV := hrV (ball_subset_closedBall (inV x hx'))
  have hplane (v : ℝ) (hv : |v-X a| ≤ r) : |A v-A (X x)| ≤ L*|v-X x| := by
    simpa [Real.dist_eq] using hLip.dist_le_mul v (hrV (mem_closedBall.mpr (by rwa [Real.dist_eq]))).1 (X x) hxV.1
  constructor
  · intro w hw
    have hwr : |w-a| ≤ 4*η := by linarith
    have H := hplane (X w) (by simpa [Real.dist_eq] using (mem_ball.mp (inV w hwr)).le)
    have E := hE w (inI w hwr) x (inI x hx')
    change |A (X w)-A (X x)| ≤ B*√|w-x|
    change |X w-X x| ≤ _ at E
    dsimp only [B]
    nlinarith [mul_le_mul_of_nonneg_left E L.coe_nonneg,Real.sqrt_nonneg |w-x|,
      mul_nonneg hK.le (Real.sqrt_nonneg |w-x|),mul_nonneg L.coe_nonneg (mul_nonneg hK.le (Real.sqrt_nonneg |w-x|))]
  · intro R hR hRη u hu h hh hhr
    have hu' : |u-a| ≤ 4*η := by linarith [abs_sub_le u x a]
    have hv' : |u+h-a| ≤ 4*η := by
      rw [show u+h-a = u-a+h by ring]
      linarith [abs_add_le (u-a) h,abs_of_pos hh,abs_sub_le u x a]
    have hux : X u < X (u+h) := C.boundary_strictMono (lt_add_of_pos_right _ hh)
    have hμ (w : ℝ) (hw : w ∈ Ioo (X u) (X (u+h))) : w ∈ closedBall (X a) r :=
      mem_closedBall.mpr (by rw [Real.dist_eq,abs_le]; have h₁ := abs_lt.mp (mem_ball.mp (inV u hu') : |X u-X a| < r)
                             have h₂ := abs_lt.mp (mem_ball.mp (inV (u+h) hv') : |X (u+h)-X a| < r)
                             constructor <;> linarith [hw.1,hw.2])
    obtain ⟨w, hw, hw'⟩ := exists_deriv_eq_slope g hux hg.continuousOn (fun w hw =>
      ((show ContDiffAt ℝ 2 g w from (hrV (hμ w hw)).2).differentiableAt (by decide)).differentiableWithinAt)
    rw [C.chord_arg_real u hh]
    change |Real.arctan ((g (X (u+h))-g (X u))/(X (u+h)-X u)) - A (X x)| ≤ _
    rw [← hw']
    have H := hplane w (mem_closedBall.mp (hμ w hw))
    have h₁ := hE u (inI u hu') x (inI x hx')
    have h₂ := hE (u+h) (inI _ hv') x (inI x hx')
    change |X u-X x| ≤ _ at h₁
    change |X (u+h)-X x| ≤ _ at h₂
    have hbas : √|u-x| ≤ √R := Real.sqrt_le_sqrt hu
    have hplus : √|u+h-x| ≤ 2*√R := by
      apply (Real.sqrt_le_iff).mpr ⟨by positivity,?_⟩
      rw [show u+h-x = (u-x)+h by ring]
      nlinarith [abs_add_le (u-x) h,abs_of_pos hh,Real.sq_sqrt hR.le]
    have hwx : |w-X x| ≤ 2*K*√R := by
      apply abs_le.mpr
      constructor
      · nlinarith [hw.1,(abs_le.mp h₁).1,mul_le_mul_of_nonneg_left hbas hK.le,
          mul_nonneg hK.le (Real.sqrt_nonneg R)]
      · nlinarith [hw.2,(abs_le.mp h₂).2,mul_le_mul_of_nonneg_left hplus hK.le]
    change |A w-A (X x)| ≤ _
    dsimp only [B]
    nlinarith [mul_le_mul_of_nonneg_left hwx L.coe_nonneg,mul_nonneg hK.le (Real.sqrt_nonneg R)]

end Muskat.Proof.CornerChart
