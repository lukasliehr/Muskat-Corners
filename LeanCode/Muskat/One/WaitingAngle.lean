module

public import Muskat.One.RadialScale
public import Muskat.One.Growth

@[expose] public section

/-! # Waiting forces a right or acute initial opening -/

set_option autoImplicit false
noncomputable section

open Set Filter MeasureTheory Metric Real
open scoped Topology

namespace Muskat.Proof

/-- At a waiting point the ray cannot shrink faster than a square root of the
pressure level: the loading bound would contradict quadratic contact growth. -/
theorem waiting_opening (S : Muskat.OneFluid) {x mL mR : ℝ} (hs : InitialSides (S.f 0) x mL mR)
    (hT : 0 < S.releaseTime x) : opening mL mR ≤ π/2 := by
  obtain ⟨F,hF⟩ := exists_pressureCoordinate S x
  obtain ⟨C,hC⟩ := exists_cornerChart_for_coordinate hF
  obtain ⟨L,hL⟩ := S.lipschitz
  let α := 1+(arctan mR-arctan mL)/π
  have hα : α*π = opening mL mR := by dsimp [α,opening]; field_simp; ring
  by_contra! h
  have hα' : 1/2 < α := by apply lt_of_mul_lt_mul_right (a := π) _ pi_pos.le; linarith
  let δ := (α-1/2)/2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let β := α-δ
  have hβ : 0 < 2*β-1 := by dsimp [β,δ]; linarith
  obtain ⟨k,hk,K,hK,r,hr,H⟩ := C.rayRadius_powers hL.continuous hs hδ
  have hradius (y : ℝ) (hy : 0 < y) : 0 < C.rayRadius y := norm_pos_iff.mpr (sub_ne_zero.mpr (fun A => by
    have H := C.F.injective A; have hh := congrArg Complex.im H; simp at hh; linarith))
  let M := K*C.rayRadius r/r^β
  have hM : 0 < M := div_pos (mul_pos hK (hradius _ hr)) (Real.rpow_pos_of_pos hr _)
  have height := (release_interval S hT.le (x := x)).1.mp le_rfl
  let c := apex (S.f 0) x
  let T := S.releaseTime x
  have no : c ∉ below (S.f T) := by change ¬S.f 0 x < S.f T x; rw [height]; exact lt_irrefl _
  have limit : Tendsto (fun y : ℝ => 16*M^2*y^(2*β-1)) (𝓝[>] 0) (𝓝 0) := by
    have hd := (tendsto_id.mono_left (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)).rpow_const_nhds_zero hβ
    simpa using hd.const_mul (16*M^2)
  have HH : T ≤ 0 := by
    apply ge_of_tendsto limit
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with y hy hry
    have hy' : 0 < y := hy
    have H₂ := (H y r hy' (le_of_lt (show y < r from hry)) le_rfl).2
    change C.rayRadius y/C.rayRadius r ≤ K*(y/r)^β at H₂
    rw [Real.div_rpow hy'.le hr.le] at H₂
    have H₃ : C.rayRadius y ≤ M*y^β := by
      apply ((div_le_iff₀ (hradius r hr)).mp H₂).trans_eq
      dsimp [M]; ring
    let w : ℂ := -(y:ℂ)*Complex.I
    have hw : w.im < 0 := by simp [w,hy']
    have he := hC hw
    have hP := hF.2.2.2.2 w hw
    rw [he] at hP
    change S.p 0 (C.F w) = -w.im at hP
    have hwim : -w.im = y := by simp [w]
    rw [hwim] at hP
    have hp := pressure_quadratic_at_contact S (s := 0) le_rfl hT no (C.F w)
    rw [sub_zero,hP,dist_eq_norm,show c = C.F 0 from C.tip.symm] at hp
    change T*y ≤ 16*(C.rayRadius y)^2 at hp
    have hsquare := (sq_le_sq₀ (hradius y hy').le (mul_pos hM (Real.rpow_pos_of_pos hy' β)).le).mpr H₃
    have eq : (y^β)^2 = y^(2*β-1)*y := by
      calc
        _ = y^(β+β) := by rw [Real.rpow_add hy',pow_two]
        _ = y^((2*β-1)+1) := by congr 1; ring
        _ = _ := by rw [Real.rpow_add hy',Real.rpow_one]
    apply le_of_mul_le_mul_right (a := y) _ hy'
    rw [mul_pow,eq] at hsquare
    nlinarith only [hp,hsquare]
  exact hT.not_ge HH

end Muskat.Proof
