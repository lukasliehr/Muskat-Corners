module

public import Muskat.Two.SelectorFits
public import Muskat.Two.SelectorPower

@[expose] public section

/-! Quantitative selector bounds obtained from a homogeneous corner profile. -/

noncomputable section

open Set Metric Filter MeasureTheory InnerProductSpace Muskat.Proof Function Real
open scoped Topology ContDiff NNReal

namespace Muskat.Two

theorem selector_flux_of_profile {W M : ℝ → ℝ} (hW : Continuous W) {x k A : ℝ}
    (hk : k ∈ Ioo (0:ℝ) 2) (hk₁ : k ≠ 1) (hA : A ≠ 0)
    (hM : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < M r)
    (H : TendstoUniformlyOn (fun r y : ℝ => (W (x+r*y)-W x)/M r)
      (fun y : ℝ => A*y^k) (𝓝[>] 0) (Icc (1/2:ℝ) 3)) :
    ∃ b : Bool, ∃ c > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ v : ℝ, |v| ≤ 1/4 →
      c*M r ≤ selectorSign b*selectorPair (deriv flankTest) W (x+r*v) r := by
  obtain ⟨b,c,hc,h⟩ := signed_flank_power hk hk₁ hA
  let η := deriv flankTest
  have hη : IsTestOn univ η := deriv_test (testOn_mono flankTest_spec (subset_univ _))
  let D := selectorNorm η
  have hD : 0 ≤ D := selectorNorm_nonneg _
  let ε := c/(2*(D+1))
  have hε : 0 < ε := div_pos hc (by positivity)
  have hec : ε*(2*(D+1)) = c := div_mul_cancel₀ _ (by positivity)
  have hconv := Metric.tendstoUniformlyOn_iff.mp H ε hε
  refine ⟨b,c/2,half_pos hc,?_⟩
  filter_upwards [hM,hconv] with r hp hr
  intro v hv
  let w (y : ℝ) := (W (x+r*(y+v))-W x)/M r
  let V (y : ℝ) := A*(y+v)^k
  have cw : Continuous w := ((hW.comp (continuous_const.add
    (continuous_const.mul (continuous_id.add continuous_const)))).sub continuous_const).div_const _
  have cV : Continuous V := continuous_const.mul (Real.continuous_rpow_const hk.1.le |>.comp (continuous_id.add continuous_const))
  have HE := selectorPair_error hη cw cV (E := ε) (by
    intro u hu
    have hu' := flankTest_spec.2.2 (tsupport_deriv_subset hu)
    have hUv : u+v ∈ Icc (1/2:ℝ) 3 := ⟨by linarith [hu'.1,(abs_le.mp hv).1],by linarith [hu'.2,(abs_le.mp hv).2]⟩
    exact (by simpa only [Real.dist_eq,abs_sub_comm,w,V] using (hr (u+v) hUv).le))
  have ih : Integrable η := hη.1.continuous.integrable_of_hasCompactSupport hη.2.1
  let P (u : ℝ) := η u * W ((x+r*v)+r*u)
  have iP : Integrable P := (hη.1.continuous.mul (hW.comp (continuous_const.add
    (continuous_const.mul continuous_id)))).integrable_of_hasCompactSupport hη.2.1.mul_right
  have hZ : (∫ y, η y) = 0 := (integral_test_affine (testOn_mono flankTest_spec (subset_univ _))).1
  have he (u : ℝ) : η u*w u = (P u-η u*W x)/M r := by dsimp [w,P]; rw [show x+r*(u+v)=x+r*v+r*u by ring]; ring
  simp only [he,integral_div,integral_sub iP (ih.mul_const _),integral_mul_const,hZ,zero_mul,sub_zero] at HE
  let T := selectorPair η W (x+r*v) r
  let U := ∫ u, η u*V u
  change |T/M r-U| ≤ ε*D at HE
  have hh : c ≤ selectorSign b*U := h v hv
  have Hσ : |selectorSign b*(T/M r)-selectorSign b*U| ≤ ε*D := by
    rw [←mul_sub,abs_mul,abs_selectorSign,one_mul]; exact HE
  have hL : c/2 ≤ selectorSign b*(T/M r) := by nlinarith [(abs_le.mp Hσ).1,hε.le,hec]
  exact (le_div_iff₀ hp).mp (by rwa [←mul_div_assoc] at hL)

theorem power_lower_of_dyadic {M : ℝ → ℝ} (hM : ∀ r > 0, 0 < M r) (hm : MonotoneOn M (Ioi 0))
    {k q : ℝ} (hk : 0 < k) (hkq : k < q)
    (hrat : Tendsto (fun r : ℝ => M (r/2)/M r) (𝓝[>] 0) (𝓝 ((1/2:ℝ)^k))) :
    ∃ a₀ > 0, ∀ᶠ r : ℝ in 𝓝[>] 0, a₀*r^q ≤ M r := by
  let h := (1/2:ℝ)
  let θ := h^q
  have hh : 0<h := by norm_num [h]
  have hh₁ : h<1 := by norm_num [h]
  have hθ : 0 < θ := rpow_pos_of_pos hh _
  have hq : 0 < q := hk.trans hkq
  have hlt : θ < h^k := Real.rpow_lt_rpow_of_exponent_gt hh hh₁ hkq
  obtain ⟨R,hR,HR⟩ := (mem_nhdsGT_iff_exists_Ioc_subset).mp (hrat.eventually_const_lt hlt)
  have H (s : ℝ) (hs : s ∈ Ioc 0 R) : θ*M s ≤ M (h*s) := by
    have he := (lt_div_iff₀ (hM s hs.1)).mp (HR hs)
    simpa [h,div_eq_mul_inv,mul_comm] using he.le
  have hDy (n : ℕ) : θ^n*M R ≤ M (h^n*R) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hR' : h^n*R ≤ R := mul_le_of_le_one_left hR.le (pow_le_one₀ hh.le hh₁.le)
      have HS := H (h^n*R) ⟨mul_pos (pow_pos hh n) hR,hR'⟩
      rw [pow_succ,pow_succ]; calc
        _ = θ*(θ^n*M R) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ih hθ.le).trans (HS.trans_eq (by ring_nf))
  let a := θ*M R/R^q
  have ha : 0 < a := div_pos (mul_pos hθ (hM R hR)) (rpow_pos_of_pos hR _)
  refine ⟨a,ha,?_⟩
  filter_upwards [Ioc_mem_nhdsGT hR] with r hr
  obtain ⟨n,hlo,hhi⟩ := exists_nat_pow_near_of_lt_one (div_pos hr.1 hR) ((div_le_one hR).mpr hr.2) hh hh₁
  have hLT : h^(n+1)*R < r := (lt_div_iff₀ hR).mp hlo
  have hLE : r ≤ h^n*R := (div_le_iff₀ hR).mp hhi
  have hθn : (h^n)^q = θ^n := by
    rw [← Real.rpow_natCast h,← Real.rpow_mul hh.le,mul_comm (n:ℝ),Real.rpow_mul hh.le,Real.rpow_natCast]
  have hqN := Real.rpow_le_rpow hr.1.le hLE hq.le
  rw [Real.mul_rpow (pow_nonneg hh.le _) hR.le,hθn] at hqN
  have hb : a*r^q ≤ θ^(n+1)*M R := by
    calc
      _ ≤ a*(θ^n*R^q) := mul_le_mul_of_nonneg_left hqN ha.le
      _ = _ := by dsimp [a]; rw [pow_succ]; field_simp [ne_of_gt (rpow_pos_of_pos hR q)]
  exact hb.trans ((hDy (n+1)).trans (hm (mul_pos (pow_pos hh _) hR) hr.1 hLT.le))

end Muskat.Two
