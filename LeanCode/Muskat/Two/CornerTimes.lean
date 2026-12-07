module

public import Muskat.Two.CornerSelection

@[expose] public section

/-! # Corner times for unequal viscosities -/

set_option autoImplicit false

noncomputable section

open Set Filter

namespace Muskat.Two

/-- At unequal viscosities the full projected corner-event set is meagre
in the closed time interval with its relative topology. -/
theorem unequalTimes {a b : ℝ} (hab : a < b) (S : TwoFluid (Icc a b)) (hμ : S.μLower ≠ S.μUpper) :
    IsMeagre (Prod.fst '' {z : Icc a b × ℝ | IsCorner (S.f z.1) z.2}) :=
  unequal_corner_times_meagre hab S hμ

end Muskat.Two
