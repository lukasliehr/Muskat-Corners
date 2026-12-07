module

public import Muskat.One.PinnedObstacle
public import Muskat.Analysis.EnergyWeak

@[expose] public section

/-! # The relaxed obstacle energy and its distributional source bounds -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory InnerProductSpace TopologicalSpace
open scoped ENNReal NNReal Topology Distributions ContDiff
namespace Muskat.Proof

abbrev RealField := Lp ℝ 2 (volume : Measure ℂ)

def affineEnergy (U : Opens ℂ) (l : EnergyPair) : Set EnergyPair := {v | v-l ∈ dirichletSpace U}

theorem convex_affineEnergy (U : Opens ℂ) (l : EnergyPair) : Convex ℝ (affineEnergy U l) := by
  intro x hx y hy a b _ _ hab
  change a • x + b • y - l ∈ dirichletSpace U
  have he : a • x + b • y - l = a • (x-l)+b • (y-l) := by
    calc
      _ = a • x + b • y - (a+b) • l := by rw [hab,one_smul]
      _ = _ := by simp only [add_smul,smul_sub]; abel
  rw [he]
  exact (dirichletSpace U).add_mem ((dirichletSpace U).smul_mem _ hx) ((dirichletSpace U).smul_mem _ hy)

theorem lp_inner_nonneg {b v : RealField} (hb : 0 ≤ b) (hv : 0 ≤ v) : 0 ≤ inner ℝ b v := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [(Lp.coeFn_nonneg b).mpr hb,(Lp.coeFn_nonneg v).mpr hv] with z h₁ h₂
  simpa using mul_nonneg h₂ h₁

theorem lp_inner_mono {b u v : RealField} (hb : 0 ≤ b) (h : u ≤ v) :
    inner ℝ b u ≤ inner ℝ b v := by
  have h' := lp_inner_nonneg hb (sub_nonneg.mpr h)
  simpa only [inner_sub_right, sub_nonneg] using h'

theorem lp_posPart_nonneg (v : RealField) : 0 ≤ (Lp.posPart v) := by
  apply (Lp.coeFn_nonneg _).mp
  filter_upwards [Lp.coeFn_posPart v] with z hz
  exact hz ▸ le_max_right _ _

theorem lp_posPart_convex (u v : RealField) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Lp.posPart (a • u + b • v)) ≤ a • (Lp.posPart u) + b • (Lp.posPart v) := by
  apply (Lp.coeFn_le _ _).mp
  filter_upwards [Lp.coeFn_posPart (a • u + b • v), Lp.coeFn_posPart u, Lp.coeFn_posPart v,
    Lp.coeFn_add (a • u) (b • v), Lp.coeFn_add (a • (Lp.posPart u)) (b • (Lp.posPart v)),
    Lp.coeFn_smul a u, Lp.coeFn_smul b v, Lp.coeFn_smul a (Lp.posPart u), Lp.coeFn_smul b (Lp.posPart v)]
    with z he hu hv hs ht hau hbv hau' hbv'
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
  rw [he,hs,ht,hau,hbv,hau',hbv',hu,hv]
  exact max_le (by gcongr <;> exact le_max_left _ _)
    (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))

def relaxedObstacleEnergy (b : RealField) (v : EnergyPair) : ℝ :=
  ‖v.2‖^2/2 + inner ℝ b (Lp.posPart v.1)

theorem existsUnique_relaxed_minimizer {U : Opens ℂ} {B : Set ℂ} (hB : IsCompact B)
    (hUB : ↑U ⊆ B) (l : EnergyPair) (b : RealField) (hb : 0 ≤ b) :
    ∃! v, v ∈ affineEnergy U l ∧ IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v := by
  have hclosed : IsClosed (affineEnergy U l) :=
    ((testJetLinear U).range.isClosed_topologicalClosure).preimage (continuous_id.sub continuous_const)
  have hc := convex_affineEnergy U l
  apply existsUnique_energy_minimizer_on hB hUB hclosed ⟨l, by simp [affineEnergy]⟩ hc
    (lift := l) (fun _ hx => hx) (fun v => inner ℝ b (Lp.posPart v.1))
  · exact (continuous_const.inner (Lp.continuous_posPart.comp continuous_fst)).continuousOn
  · refine ⟨hc,?_⟩
    intro x hx y hy a b' ha hb' _
    exact (lp_inner_mono hb (lp_posPart_convex x.1 y.1 ha hb')).trans_eq (by
      simp only [inner_add_right,real_inner_smul_right,smul_eq_mul])
  · refine ⟨0,?_⟩
    rintro _ ⟨x, _, rfl⟩
    exact lp_inner_nonneg hb (lp_posPart_nonneg x.1)

theorem lp_posPart_step {q : RealField} (v : RealField) (hq : 0 ≤ q)
    {r : ℝ} (hr : 0 ≤ r) :
    (Lp.posPart (v+r • q)) ≤ (Lp.posPart v)+r • q ∧ (Lp.posPart (v-r • q)) ≤ (Lp.posPart v) := by
  constructor
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_posPart (v+r • q),Lp.coeFn_posPart v, Lp.coeFn_smul r q,
      Lp.coeFn_add v (r • q),Lp.coeFn_add (Lp.posPart v) (r • q),(Lp.coeFn_nonneg _).mpr hq]
      with z h₁ h₂ h₃ h₄ h₅ h₆
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at *
    rw [h₁,h₄,h₅,h₃,h₂]
    exact max_le (by linarith [le_max_left (v z) 0])
      (add_nonneg (le_max_right _ _) (mul_nonneg hr h₆))
  · apply (Lp.coeFn_le _ _).mp
    filter_upwards [Lp.coeFn_posPart (v-r • q),Lp.coeFn_posPart v, Lp.coeFn_smul r q,
      Lp.coeFn_sub v (r • q),(Lp.coeFn_nonneg _).mpr hq] with z h₁ h₂ h₃ h₄ h₅
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at *
    rw [h₁,h₂,h₄,h₃]
    exact max_le_max (sub_le_self _ (mul_nonneg hr h₅)) le_rfl

/-- Test the relaxed minimizer in both directions. The positive part is
monotone and changes by at most the positive variation. -/
theorem relaxed_first_variation {U : Opens ℂ} {l v d : EnergyPair} {b : RealField}
    (hb : 0 ≤ b) (hv : v ∈ affineEnergy U l)
    (hmin : IsMinOn (relaxedObstacleEnergy b) (affineEnergy U l) v)
    (hd : d ∈ dirichletSpace U) (hn : 0 ≤ d.1) :
    0 ≤ -inner ℝ v.2 d.2 ∧ -inner ℝ v.2 d.2 ≤ inner ℝ b d.1 := by
  let A := inner ℝ v.2 d.2
  let Q := ‖d.2‖^2
  have bounds (r : ℝ) (hr : 0 < r) :
      0 ≤ -A + r*Q/2 ∧ 0 ≤ A + inner ℝ b d.1 + r*Q/2 := by
    have mem (a : ℝ) : v + a • d ∈ affineEnergy U l := by
      change v + a • d - l ∈ dirichletSpace U
      rw [show v + a • d - l = (v-l) + a • d by abel]
      exact (dirichletSpace U).add_mem hv ((dirichletSpace U).smul_mem _ hd)
    have hplus := isMinOn_iff.mp hmin _ (mem r)
    have hminus := isMinOn_iff.mp hmin _ (mem (-r))
    have step := lp_posPart_step v.1 hn hr.le
    have hp := lp_inner_mono hb step.1
    have hm := lp_inner_mono hb step.2
    rw [inner_add_right,real_inner_smul_right] at hp
    change ‖v.2‖^2/2 + _ ≤ ‖v.2+r • d.2‖^2/2 + inner ℝ b (Lp.posPart (v.1+r • d.1)) at hplus
    change ‖v.2‖^2/2 + _ ≤ ‖v.2+(-r) • d.2‖^2/2 + inner ℝ b (Lp.posPart (v.1+(-r) • d.1)) at hminus
    simp only [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,
      norm_sub_sq_real,abs_of_pos hr,neg_smul,← sub_eq_add_neg] at hplus hminus
    dsimp [A,Q]
    constructor
    · apply nonneg_of_mul_nonneg_right _ hr
      nlinarith only [hminus,hm]
    · apply nonneg_of_mul_nonneg_right _ hr
      nlinarith only [hplus,hp]
  have hlim (x : ℝ) : Tendsto (fun r : ℝ => x+r*Q/2) (𝓝[>] 0) (𝓝 x) := by
    have hc : Continuous (fun r : ℝ => x+r*Q/2) := by fun_prop
    have H := hc.continuousAt (x := (0:ℝ))
    simpa only [zero_mul,zero_div,add_zero] using H.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  have late (i : ℝ → Prop) (hi : ∀ r > 0, i r) : ∀ᶠ r in 𝓝[>] (0:ℝ), i r :=
    eventually_of_mem self_mem_nhdsWithin hi
  have h₁ := ge_of_tendsto (hlim (-A)) (late _ (fun r hr => (bounds r hr).1))
  have h₂ := ge_of_tendsto (hlim (A+inner ℝ b d.1)) (late _ (fun r hr => (bounds r hr).2))
  exact ⟨h₁, by change -A ≤ _; linarith⟩

end Muskat.Proof
