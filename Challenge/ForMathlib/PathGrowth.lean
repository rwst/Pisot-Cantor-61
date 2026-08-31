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

/-!
# Challenge: the edge sets of a transfer operator (`ForMathlib/Combinatorics/PathGrowth.lean`)
-/

namespace PathGrowth

variable {V A : Type*} [DecidableEq V] [DecidableEq A]

/-- The edges of `E` leaving the state `s`. -/
def outEdges (E : Finset (V × A × V)) (s : V) : Finset (V × A × V) :=
  E.filter fun e => e.1 = s

/-- The edge set of the transfer operator with successor map `tgt`: one edge `(s, c, tgt s c)` per
state and label. -/
def detE [Fintype V] [Fintype A] (tgt : V → A → V) : Finset (V × A × V) :=
  Finset.univ.image fun p : V × A => (p.1, p.2, tgt p.1 p.2)

end PathGrowth
