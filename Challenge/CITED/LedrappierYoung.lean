/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Data.Int.Star
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Challenge.BB61.PressureCriterion

/-!
# Challenge: the Ledrappier–Young floor constant (`CITED/LedrappierYoung.lean`)

`LY.hMin` is repeated because Theorem B(iv) mentions it.  The cited axiom
`LY.entropyRate_floor` is repeated because `comparator/cited-ly.json` **permits** it: a
permitted axiom is looked up in the challenge environment too, so the challenge has to pin down
exactly which statement the lane is allowed to assume.
-/

namespace LY

open MeasureTheory BB61

/-- `h_min(α) = (1/log α + 1/log(1/ρ))⁻¹` at degree two, with `ρ = |β|` the conjugate modulus.
For a unit this is `½ log α` (`hMin_eq_of_unit`). -/
noncomputable def hMin (P : QuadSetup) : ℝ :=
  (1 / Real.log P.α + 1 / Real.log (1 / |P.β|))⁻¹

/-- **The entropy floor** (`note-1061-M3.html` Theorem 11, quadratic-unit case; [You82] Thm 4.4,
[LY85] II, [BPS99]).

A `σ`-invariant Borel probability measure on the full `2`-shift whose push-forward under the
factor map `F` of `BB61/Factor.lean` is Lebesgue measure on the circle has entropy at least
`h_min(α)`, relative to the time-zero coordinate partition.

Recorded as a cited `axiom`.  The M1 coding, ergodic decomposition, affinity of entropy, the
factor inequality and the Kolmogorov–Sinai generator theorem are folded into the citation
(module doc, items 1–5); `α` is required to be a quadratic **unit** because that is what makes
`M̄` an automorphism, which the hyperbolic dimension theory needs. -/
axiom entropyRate_floor (P : QuadSetup) (hα : 2 < P.α) (hunit : P.b = 1 ∨ P.b = -1)
    (μ : Measure Shift) [IsProbabilityMeasure μ]
    (hinv : Measure.map shiftZ μ = μ)
    (hmap : Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ)))) :
    hMin P ≤ entropyRate shiftZ μ coordPartition

end LY
