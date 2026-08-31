/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Challenge.BB61.Defs

/-!
# Challenge: the Route A constants (`BB61/RouteAConstants.lean`)

The four definitions of the compared closure whose bodies mention a real numeral `≥ 2`.  They
share one module — here and in the development — so that both environments mint exactly one
`Nat.AtLeastTwo` witness and give it the same name; see the development module's doc.
-/

noncomputable section

namespace BB61

namespace QuadSetup

variable (P : QuadSetup)

/-- **The Route A exponent** `A(α) = log2/log α + log2/log(1/ρ)` of M1 Corollary 5, the sum
of the box dimensions of the Cantor set `C(α)` and of the window `K`. -/
noncomputable def routeAExponent : ℝ :=
  Real.log 2 / Real.log P.α + Real.log 2 / Real.log |P.β|⁻¹

/-- `L = log₂ α`, the first of the two coordinates of the normal form: the reciprocal of
`dim_B C(α)`. -/
def logAlpha : ℝ := Real.logb 2 P.α

end QuadSetup

/-- **The note's covering total** `T(M,M') = 2^{M+M'}(α^{-M} + C ρ^{M'}/(1-ρ))`: the number
of covering intervals times a bound for each one's length.  `C` is left free — the note uses
`C_α = Σ_{j≥2}|α_j - 1|`, `BB61/Covering.lean` uses the bound `1 + ρ`. -/
def coverTotal (α ρ C : ℝ) (M M' : ℕ) : ℝ :=
  2 ^ (M + M') * ((α⁻¹) ^ M + C * ρ ^ M' / (1 - ρ))

/-- The note's `(2/a)^{1/(d-1)}`. -/
def familyConjBound (d a : ℕ) : ℝ := ((2 : ℝ) / (a : ℝ)) ^ (((d - 1 : ℕ) : ℝ)⁻¹)

end BB61

end
