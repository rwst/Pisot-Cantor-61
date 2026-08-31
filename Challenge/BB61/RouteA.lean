/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Homeomorph.Lemmas
import Challenge.BB61.Covering
import Challenge.ForMathlib.ModOne

/-!
# Challenge: **Theorem D** at `α = 2 + √5`
-/

namespace BB61

/-- **Theorem D** at `α = 2 + √5`: 10.61 holds there in the strong form — one explicit open
interval `J ⊆ (0,1)`, uniform in `ξ ∈ C(α)` and in `n`, that every orbit misses. -/
theorem routeA_two_add_sqrt5 :
    ∃ x r : ℝ, 0 < r ∧ Set.Ioo (x - r) (x + r) ⊆ Set.Ioo 0 1 ∧
      ∀ ξ ∈ cantorSet (2 + Real.sqrt 5), ∀ n : ℕ,
        Int.fract (ξ * (2 + Real.sqrt 5) ^ n) ∉ Set.Ioo (x - r) (x + r) := sorry

/-- **Theorem D** at `α = 2 + √5`: Problem 10.61 itself. -/
theorem two_add_sqrt5_not_equidistributed
    (ξ : ℝ) (hξ : ξ ∈ cantorSet (2 + Real.sqrt 5)) :
    ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * (2 + Real.sqrt 5) ^ n) := sorry

end BB61
