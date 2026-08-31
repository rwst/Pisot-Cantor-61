/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Challenge.BB61.Defs
import Challenge.BB61.RouteAConstants
import Challenge.BB61.Criterion

/-!
# Challenge: the normal-form coordinate, and **Theorem C(ii)** (Corollary 5.5)
-/

noncomputable section

namespace BB61

open Filter Topology

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem C(ii)** (Corollary 5.5, the complete quadratic answer).
`A(α) < 1 ↔ (log₂ α - 1)(log₂(α/|b|) - 1) > 1`, with `|b| = |N(α)|` the norm. -/
theorem routeAExponent_lt_one_iff_quadratic (hb : P.b ≠ 0) :
    P.routeAExponent < 1 ↔
      1 < (P.logAlpha - 1) * (P.logAlpha - Real.logb 2 |(P.b : ℝ)| - 1) := sorry

end QuadSetup

end BB61

end
