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
import Challenge.BB61.Factor
import Challenge.ForMathlib.ModOne
import Challenge.ForMathlib.PressureTransfer

/-!
# Challenge: the coordinate partition, and **Theorem B(ii)** (Theorems 4.2 and 4.5)
-/

namespace BB61

open MeasureTheory Dynamics PathGrowth

/-- The **time-zero coordinate partition** of `Shift = ℤ → Bool`: the two cells `{ω | ω 0 = false}`
and `{ω | ω 0 = true}`.  Its dynamical joins `⋁_{i<n} σ^{-i}P` are the cylinders on the coordinate
window `[0, n)`, so `Dynamics.partitionPressure shiftZ ψ coordPartition` is the topological
pressure of `ψ` computed over cylinders — the quantity every pressure machine of M3/M4 computes. -/
def coordPartition : Shift → Bool := fun ω => ω 0

/-- **Theorem B(ii)** (Theorem 4.2, the pressure criterion).  A bounded measurable potential
that every counterexample measure annihilates, an entropy floor for those measures, and a
pressure below the floor, prove 10.61 at `α`. -/
theorem forall_not_equidistributed_of_partitionPressure_lt (P : QuadSetup) {hmin C : ℝ}
    {ψ : Shift → ℝ} (hmeas : Measurable ψ) (hC : ∀ ω, |ψ ω| ≤ C)
    (hann : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) → ∫ ω, ψ ω ∂μ = 0)
    (hfloor : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) →
      hmin ≤ entropyRate shiftZ μ coordPartition)
    (hpress : partitionPressure shiftZ ψ coordPartition < (hmin : EReal)) :
    ∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n := sorry

/-- **Theorem B(ii), machine form** (Theorem 4.5): a bounded Borel potential, a transfer bound
for it on a finite state set, an integer vector certificate `b·(Mv) ≤ a·v`, the Lebesgue mean
`m` and the floor `h_min`, with `log(a/b) - m < h_min`. -/
theorem forall_not_equidistributed_of_transferBound (P : QuadSetup) {V : Type*}
    [Fintype V] [DecidableEq V] {g : Shift → ℝ} (hmeas : Measurable g) {Cg : ℝ}
    (hCg : ∀ ω, |g ω| ≤ Cg) (B : TransferBound shiftZ g coordPartition V) {a b : ℕ}
    (hb : 0 < b) (ha : 0 < a) (v : V → ℕ) (hv : ∀ q, 1 ≤ v q)
    (hcert : ∀ q, b * ∑ e ∈ outEdges (detE B.tgt) q, B.weight e.1 e.2.1 * v e.2.2 ≤ a * v q)
    {m hmin : ℝ}
    (hann : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) → ∫ ω, g ω ∂μ = m)
    (hfloor : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) →
      hmin ≤ entropyRate shiftZ μ coordPartition)
    (hlt : Real.log ((a : ℝ) / b) - m < hmin) :
    ∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n := sorry

end BB61
