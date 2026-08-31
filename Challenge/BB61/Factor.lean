/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Challenge.BB61.Defs

/-!
# Challenge: the shift, the two halves and the factor map (`BB61/Factor.lean`)
-/

namespace BB61

open Filter Topology

/-- The two-sided full `2`-shift space `{0,1}^ℤ`, with the product topology. -/
abbrev Shift : Type := ℤ → Bool

/-- The left shift `(σ ω)_k = ω_{k+1}` on `{0,1}^ℤ`. -/
def shiftZ (ω : Shift) : Shift := fun k => ω (k + 1)

theorem continuous_shiftZ : Continuous shiftZ :=
  continuous_pi fun k => continuous_apply (k + 1)

/-- The future half `ω⁺ = (ω_1, ω_2, …)`, zero-indexed. -/
def futures (ω : Shift) : ℕ → Bool := fun j => ω ((j : ℤ) + 1)

/-- The past half `ω⁻ = (ω_0, ω_{-1}, ω_{-2}, …)`, zero-indexed. -/
def pasts (ω : Shift) : ℕ → Bool := fun m => ω (-(m : ℤ))

namespace QuadSetup

variable (P : QuadSetup)

/-- The window coefficient `c_m = (β-1) βᵐ` (M1 Lemma 2, degree two). -/
noncomputable def cCoef (m : ℕ) : ℝ := (P.β - 1) * P.β ^ m

/-- **The window map** `S(δ) = ∑_{m≥0} c_m δ_m` (M1 Lemma 6); its image is the compact
set `K` of M1 Lemma 3. -/
noncomputable def wVal (δ : ℕ → Bool) : ℝ := ∑' m : ℕ, P.cCoef m * dR δ m

/-- The factor map before reduction mod one: `t(ω⁺) - S(ω⁻)`. -/
noncomputable def fRaw (ω : Shift) : ℝ := piVal P.α (futures ω) - P.wVal (pasts ω)

/-- **The factor map** `F : {0,1}^ℤ → 𝕋` of M1 Lemma 6. -/
noncomputable def fMap (ω : Shift) : AddCircle (1 : ℝ) := ((P.fRaw ω : ℝ) : AddCircle (1 : ℝ))

end QuadSetup

end BB61
