/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homeomorph.Lemmas
import Challenge.BB61.Defs
import Challenge.BB61.RouteAConstants
import Challenge.ForMathlib.ModOne

/-!
# Challenge: the Route A exponent, and **Theorem C(i)** (Theorem 5.2(iv))
-/

namespace BB61

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem C(i)** (Theorem 5.2(iv)).  Problem 10.61 holds at every **quadratic** setup with
`A(α) < 1`.  The note states Theorem C(i) for a Pisot number of any degree `d ≥ 2`; this is the
degree-two case, and the only form proved.  It is the sole statement here that turns
`A(α) < 1` into non-equidistribution, so the arbitrary-degree results of Theorem C(iii) stop
short of Problem 10.61. -/
theorem not_equidistributed_of_routeAExponent_lt_one
    (hβ : P.β ≠ 0) (h : P.routeAExponent < 1) :
    ∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n := sorry

end QuadSetup

end BB61
