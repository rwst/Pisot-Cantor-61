/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Challenge: the Cantor set and the quadratic setting (`BB61/Defs.lean`)

Copied verbatim from the development.  `comparator` compares the whole definitional closure of
each certified statement, so every definition a statement mentions is repeated here — in the
module that owns it upstream, because the auxiliary constants Lean lifts out of a definition
are named after their owner and shared per module.
-/

namespace BB61

/-- The digit `ε k ∈ {0,1}` as a real number. -/
def dR (ε : ℕ → Bool) (k : ℕ) : ℝ := if ε k then 1 else 0

/-- The Cantor map: `piVal α ε = (α-1) ∑_{k≥0} ε k · α^{-(k+1)}`, so that
`cantorSet α = C(α)` of [Bug12] Problem 10.61. -/
noncomputable def piVal (α : ℝ) (ε : ℕ → Bool) : ℝ :=
  (α - 1) * ∑' k : ℕ, dR ε k * (α⁻¹) ^ (k + 1)

/-- `C(α)`, the Cantor set of Problem 10.61. -/
noncomputable def cantorSet (α : ℝ) : Set ℝ := Set.range (piVal α)

/-! ## The quadratic setting -/

/-- The data Route A consumes at degree two: a real root `α > 1` of a monic integer
quadratic `X² - aX - b`, whose conjugate `β = a - α` lies strictly inside the unit disc.
Neither irreducibility nor `α > 2` is needed: the fields carry exactly the three facts
every lemma uses. -/
structure QuadSetup where
  /-- the linear coefficient — the trace of the quadratic -/
  a : ℤ
  /-- the constant coefficient — minus the norm -/
  b : ℤ
  /-- the distinguished real root -/
  α : ℝ
  /-- `α` is a root of `X² - aX - b` -/
  root : α ^ 2 = a * α + b
  /-- `α` exceeds one -/
  one_lt : 1 < α
  /-- the conjugate `a - α` lies strictly inside the unit interval in modulus -/
  conj_lt : |(a : ℝ) - α| < 1

namespace QuadSetup

variable (P : QuadSetup)

/-- The algebraic conjugate `β = a - α` of `α`. -/
noncomputable def β : ℝ := (P.a : ℝ) - P.α

end QuadSetup

end BB61
