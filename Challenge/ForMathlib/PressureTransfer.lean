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
import Challenge.ForMathlib.TopologicalPressure
import Challenge.ForMathlib.PathGrowth

/-!
# Challenge: transfer bounds (`ForMathlib/Dynamics/PressureTransfer.lean`)
-/

open Filter MeasureTheory PathGrowth ExpGrowth
open scoped ENNReal

namespace Dynamics

variable {α ι V : Type*} [MeasurableSpace α]

/-- A **transfer bound** for `(T, φ, P)` on the finite state set `V`: a state observable driven by
the partition symbol, together with integer edge weights dominating `exp φ`.

The two axioms are exactly what a window machine provides: the window slides deterministically as
the next symbol is read, and the potential on a window is bounded by the weight recorded for that
window. -/
structure TransferBound (T : α → α) (φ : α → ℝ) (f : α → ι) (V : Type*) where
  /-- The finite-state observable. -/
  state : α → V
  /-- The successor map: reading a symbol moves the state. -/
  tgt : V → ι → V
  /-- The edge weights. -/
  weight : V → ι → ℕ
  /-- The state is driven by the partition symbol. -/
  state_apply : ∀ x, state (T x) = tgt (state x) (f x)
  /-- The weight of an edge dominates `exp` of the potential. -/
  exp_le : ∀ x, Real.exp (φ x) ≤ weight (state x) (f x)

end Dynamics
