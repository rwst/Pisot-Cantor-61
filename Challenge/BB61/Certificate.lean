/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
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
import Challenge.BB61.Factor
import Challenge.BB61.Invariant

/-!
# Challenge: `M(σ)` and trigonometric polynomials (`BB61/Certificate.lean`)
-/

namespace BB61

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

/-! ## `M(σ)`, the invariant measures of the full two-shift -/

/-- `M(σ)`: the set of shift-invariant Borel probability measures on `{0,1}^ℤ`. -/
def invMeasures : Set (ProbabilityMeasure Shift) :=
  {μ | pmap continuous_shiftZ.measurable μ = μ}

/-! ## Trigonometric polynomials on the circle -/

/-- The real trigonometric polynomial `Re ∑_{h ∈ H} a_h e(h ·)` on `𝕋 = ℝ/ℤ`. -/
noncomputable def trigPoly (H : Finset ℤ) (a : ℤ → ℂ) : AddCircle (1 : ℝ) →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact
    ⟨fun z => (∑ h ∈ H, a h * fourier h z).re,
      Complex.continuous_re.comp (continuous_finsetSum _ fun h _ =>
        continuous_const.mul (map_continuous (fourier h)))⟩

end BB61
