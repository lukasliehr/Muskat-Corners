module

public import Muskat.Two.HolderRepresentative

@[expose] public section

/-! Selection of large scales with simultaneous control on every larger
disk. This allows extraction of a single entire, sublinearly growing limit. -/

set_option autoImplicit false

noncomputable section

open Set Filter MeasureTheory InnerProductSpace Metric Muskat.Proof ContinuousLinearMap
open scoped Topology ContDiff

namespace Muskat.Two

/-- At each selected radius the normalized growth is within a factor two
of its tail supremum. The ratio bound holds for every dilation at once. -/
theorem select_blowdown_scales {N : ℝ → ℝ} (hN : Monotone N) {r₀ : ℝ} (h0 : 0 < N r₀)
    {a b C : ℝ} (hC : 0 ≤ C) (hab : a < b) (hbound : ∀ R ≥ 1,N R ≤ C*R^a) :
    ∃ r : ℕ → ℝ, Tendsto r atTop atTop ∧ ∀ n, 1 ≤ r n ∧ 0 < N (r n) ∧
      ∀ scale : ℝ, 1 ≤ scale → N (scale*r n) ≤ 2*scale^b*N (r n) := by
  let G (R : ℝ) := N R/R^b
  have hb (R : ℝ) (hr : 1 ≤ R) : G R ≤ C := by
    have hp := zero_lt_one.trans_le hr
    apply (div_le_iff₀ (Real.rpow_pos_of_pos hp b)).mpr
    exact (hbound R hr).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hr hab.le) hC)
  have he (n : ℕ) : ∃ R ≥ max (n+1:ℝ) r₀, 0 < N R ∧
      ∀ s ≥ R, G s ≤ 2*G R := by
    let T := max (n+1:ℝ) r₀
    let A := G '' Ici T
    have hT : 1 ≤ T := (show 1 ≤ (n+1:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]).trans (le_max_left ..)
    have hNT : 0 < N T := h0.trans_le (hN (le_max_right ..))
    have hgT : 0 < G T := div_pos hNT (Real.rpow_pos_of_pos (zero_lt_one.trans_le hT) _)
    have hmem : G T ∈ A := ⟨T,mem_Ici.mpr le_rfl,rfl⟩
    have hba : BddAbove A := ⟨C,fun x ⟨r,hr,he⟩ => he ▸ hb r (hT.trans hr)⟩
    have hsup := hgT.trans_le (le_csSup hba hmem)
    obtain ⟨v,hv,hv'⟩ := exists_lt_of_lt_csSup (s := A) ⟨_,hmem⟩ (by linarith : sSup A/2 < sSup A)
    obtain ⟨R,hR,rfl⟩ := hv
    refine ⟨R,hR,hNT.trans_le (hN hR),?_⟩
    intro s hs
    have hm : G s ∈ A := ⟨s,hR.trans hs,rfl⟩
    linarith [le_csSup hba hm]
  choose r hr hp hq using he
  refine ⟨r,?_,?_⟩
  · apply tendsto_atTop_mono' atTop (.of_forall fun n => (le_max_left ..).trans (hr n))
    exact tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  · intro n
    have hR : 1 ≤ r n := (show 1 ≤ (n+1:ℝ) by linarith [Nat.cast_nonneg (α := ℝ) n]).trans
      ((le_max_left ..).trans (hr n))
    refine ⟨hR,hp n,?_⟩
    intro factor hfactor
    have hpos := zero_lt_one.trans_le hR
    have hposF := zero_lt_one.trans_le hfactor
    have hh := hq n (factor*r n) (le_mul_of_one_le_left hpos.le hfactor)
    change N (factor*r n)/(factor*r n)^b ≤ 2*(N (r n)/(r n)^b) at hh
    rw [Real.mul_rpow hposF.le hpos.le,div_le_iff₀ (mul_pos (Real.rpow_pos_of_pos hposF _) (Real.rpow_pos_of_pos hpos _))] at hh
    exact hh.trans_eq (by field_simp [(Real.rpow_pos_of_pos hpos _).ne'])

/-- Maximum of the combined amplitudes on a closed disk. -/
def pairAmplitude (u v : ℂ → ℝ) (r : ℝ) := sSup ((fun z => |u z|+|v z|) '' closedBall 0 (max r 0))

theorem pairAmplitude_attained {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) (r : ℝ) :
    ∃ z ∈ closedBall (0:ℂ) (max r 0), |u z|+|v z| = pairAmplitude u v r := by
  let K := closedBall (0:ℂ) (max r 0)
  have hc := (hu.abs.add hv.abs)
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨z,hz,hmax⟩ := hK.exists_isMaxOn (show K.Nonempty from ⟨0,mem_closedBall_self (le_max_right ..)⟩) hc.continuousOn
  refine ⟨z,hz,le_antisymm ?_ ?_⟩
  · exact le_csSup ((hK.image hc).bddAbove) ⟨z,hz,rfl⟩
  · change sSup ((fun z => |u z|+|v z|) '' K) ≤ _
    apply csSup_le (s := (fun z : ℂ => |u z|+|v z|) '' K) ⟨|u z|+|v z|,z,hz,rfl⟩
    rintro y ⟨w,hw,rfl⟩
    exact hmax hw

theorem pairAmplitude_bound {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) {r : ℝ} {z : ℂ}
    (hz : z ∈ closedBall (0:ℂ) (max r 0)) : |u z|+|v z| ≤ pairAmplitude u v r :=
  le_csSup (((isCompact_closedBall (0:ℂ) (max r 0)).image (hu.abs.add hv.abs)).bddAbove) ⟨z,hz,rfl⟩

theorem pairAmplitude_mono {u v : ℂ → ℝ} (hu : Continuous u) (hv : Continuous v) :
    Monotone (pairAmplitude u v) := by
  intro r R hr
  obtain ⟨z,hz,he⟩ := pairAmplitude_attained hu hv r
  rw [← he]
  exact pairAmplitude_bound hu hv (closedBall_subset_closedBall (max_le_max_right _ hr) hz)

end Muskat.Two
