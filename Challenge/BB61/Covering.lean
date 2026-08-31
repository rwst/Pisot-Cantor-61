/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Challenge.BB61.Defs

/-!
# Challenge: the covering radius, and **Theorem C(i)** (Theorem 5.2(ii))
-/

namespace BB61

open Finset MeasureTheory

namespace QuadSetup

variable (P : QuadSetup)

/-- The covering radius `δ = α^{-M} + (1+|β|)|β|^{M'}/(1-|β|)`. -/
noncomputable def delta (M M' : ℕ) : ℝ :=
  (P.α⁻¹) ^ M + (1 + |P.β|) * |P.β| ^ M' / (1 - |P.β|)

/-- **Theorem C(i)** (Theorem 5.2(ii), the avoided arc).  If the numeric certificate holds at
depths `(M, M')` with integer-part bound `K`, there is one open interval `J ⊆ (0,1)`, uniform in
`ξ ∈ C(α)` and in `n`, that every orbit misses at every time. -/
theorem exists_avoided_interval (M M' K : ℕ)
    (hK : (1 + |P.β|) / (1 - |P.β|) + 1 ≤ (K : ℝ))
    (hcert : ((2 ^ M * 2 ^ M' * (2 * K + 1) : ℕ) : ℝ) * (2 * P.delta M M') < 1) :
    ∃ x r : ℝ, 0 < r ∧ Set.Ioo (x - r) (x + r) ⊆ Set.Ioo 0 1 ∧
      ∀ (ε : ℕ → Bool) (n : ℕ),
        Int.fract (piVal P.α ε * P.α ^ n) ∉ Set.Ioo (x - r) (x + r) := sorry

end QuadSetup

end BB61
