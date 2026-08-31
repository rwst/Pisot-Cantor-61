/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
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
import Mathlib.Tactic.Positivity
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
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Round
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Set.Card
import Challenge.BB61.Certificate
import Challenge.ForMathlib.ModOne

/-!
# Challenge: **Theorem A(i)** and **Theorem A(ii)**

Corollary 2.10 — the reduction of Problem 10.61 to the invariant measures of the full two-shift
is an *equivalence* — and Theorem 3.1: every true instance has a finite trigonometric
certificate.
-/

namespace BB61

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem A(i)** (Corollary 2.10).  There is a `ξ ∈ C(α)` with `(ξ αⁿ)` uniformly
distributed modulo one **iff** the full `2`-shift carries a `σ`-invariant Borel probability
measure `μ` with `F_*μ = Leb_𝕋`. -/
theorem equidistributed_iff_exists_invariant_measure :
    (∃ ξ ∈ cantorSet P.α, IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n)
      ↔ ∃ μ : Measure Shift, IsProbabilityMeasure μ ∧ Measure.map shiftZ μ = μ ∧
        Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) := sorry

/-- **Theorem A(ii)** (Theorem 3.1, completeness).  10.61 holds at `α` **iff** a finite
certificate witnesses it: a mean-zero real trigonometric polynomial `G` on `𝕋` and a `c > 0`
with `∫ G ∘ F dμ ≥ c` for every `σ`-invariant `μ`. -/
theorem forall_not_equidistributed_iff_exists_trigCertificate :
    (∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n)
      ↔ ∃ (H : Finset ℤ) (a : ℤ → ℂ) (c : ℝ), (0 : ℤ) ∉ H ∧ 0 < c ∧
        ∫ z, trigPoly H a z ∂(volume : Measure (AddCircle (1 : ℝ))) = 0 ∧
        ∀ μ ∈ invMeasures, c ≤ ∫ ω, trigPoly H a (P.fMap ω) ∂(μ : Measure Shift) := sorry

end QuadSetup

end BB61
