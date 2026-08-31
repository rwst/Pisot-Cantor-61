/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Challenge.ForMathlib.PisotNumber
import Challenge.BB61.RouteAConstants

/-!
# Challenge: the family `X^d - aX^{d-1} - 1`, and **Theorem C(iii)** (Theorem 5.4)
-/

noncomputable section

namespace BB61

open Polynomial

variable {d a : ℕ}

/-- `p_{d,a}(X) = X^d - a X^{d-1} - 1`, the family of M2 Theorem 5. -/
def familyPoly (d a : ℕ) : Polynomial ℤ :=
  X ^ d - C (a : ℤ) * X ^ (d - 1) - 1

/-- **Theorem C(iii)** (Theorem 5.4(i)).  The real root `α > a` of `X^d - aX^{d-1} - 1` is a
Pisot number. -/
theorem isPisot_family (hd : 2 ≤ d) (ha : 3 ≤ a) {α : ℝ} (hlt : (a : ℝ) < α)
    (hroot : α ^ d - (a : ℝ) * α ^ (d - 1) - 1 = 0) : IsPisot α := sorry

/-- **Theorem C(iii)** (Theorem 5.4(ii)).  Every conjugate has modulus at most
`(2/a)^{1/(d-1)}`. -/
theorem norm_le_familyConjBound (hd : 2 ≤ d) (ha : 3 ≤ a) {α : ℝ} (hlt : (a : ℝ) < α)
    (hroot : α ^ d - (a : ℝ) * α ^ (d - 1) - 1 = 0)
    {z : ℂ} (hz : z ∈ ((familyPoly d a).map (Int.castRingHom ℂ)).roots) (hne : z ≠ (α : ℂ)) :
    ‖z‖ ≤ familyConjBound d a := sorry

/-- **Theorem C(iii)** (Theorem 5.4(iii)).  A conditional inequality about two reals: if
`a ≥ 2^{d+1}`, `a < α`, `0 < ρ` and `a·ρ^{d-1} ≤ 2`, then the Route A exponent formed from `α`
and `ρ` is below one.  It does not mention the family polynomial and is not a
non-equidistribution statement; it is an **ingredient**.  Nothing here carries it to Problem
10.61 above degree two, since Theorem C(i) is stated for a `QuadSetup`.  At `d = 2` the family's
members are quadratic and the first of them is `2 + √5`, which Theorem D certifies directly. -/
theorem routeA_family_lt_one (hd : 2 ≤ d) (ha : 2 ^ (d + 1) ≤ a) {α ρ : ℝ}
    (hlt : (a : ℝ) < α) (hρ0 : 0 < ρ) (hρ : (a : ℝ) * ρ ^ (d - 1) ≤ 2) :
    Real.log 2 / Real.log α + Real.log 2 / Real.log ρ⁻¹ < 1 := sorry

end BB61

end
