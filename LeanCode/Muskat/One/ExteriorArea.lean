module

public import Muskat.One.ReflectedCollar
public import Muskat.One.TraceCutoffs

@[expose] public section

/-! The weighted physical Dirichlet and potential energy in the reflected chart. -/

noncomputable section

open Set Metric Filter Function Real InnerProductSpace MeasureTheory
open scoped Topology ContDiff NNReal ENNReal ComplexConjugate

namespace Muskat.Proof

def exteriorRect (a : ℝ) : Set ℂ := upperRect (4*a) 0 ∩ {w | 0 < w.im}

theorem measurableSet_exteriorRect (a : ℝ) : MeasurableSet (exteriorRect a) := by
  let U := upperRect (4*a) 0
  have hU : MeasurableSet U := (measurableSet_le measurable_const Complex.continuous_re.measurable).inter
    ((measurableSet_le Complex.continuous_re.measurable measurable_const).inter
    ((measurableSet_le measurable_const Complex.continuous_im.measurable).inter
    (measurableSet_le Complex.continuous_im.measurable measurable_const)))
  exact hU.inter (isOpen_lt continuous_const Complex.continuous_im).measurableSet

def exteriorWeight {a : ℝ} (ha : 0 < a) (w : ℂ) : ℝ := traceCutoff a ha w.re/w.re

theorem exteriorWeight_measurable {a : ℝ} (ha : 0 < a) : Measurable (exteriorWeight ha) :=
  (((traceCutoff a ha).continuous.comp Complex.continuous_re).measurable.div Complex.continuous_re.measurable)

def CornerChart.exteriorArea {g : ℝ → ℝ} {x₀ : ℝ} (C : CornerChart g x₀) {y a : ℝ}
    (hy : 0 < y) (ha : 0 < a) (V : ℂ → ℝ) : ℝ≥0∞ :=
  ∫⁻ w in exteriorRect a, ENNReal.ofReal ((exteriorWeight ha w)^2 *
    (‖deriv (C.scaledMap y) (conj w)‖^2 * (gradientPair V V ((C.scaledChart hy).reflectedMap w) +
      V ((C.scaledChart hy).reflectedMap w))))

end Muskat.Proof
