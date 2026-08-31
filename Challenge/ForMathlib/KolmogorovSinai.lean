/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Challenge: measure entropy relative to a partition (`ForMathlib/Dynamics/KolmogorovSinai.lean`)
-/

open Filter Topology
open scoped ENNReal

namespace MeasureTheory

open Real

variable {α β ι κ : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The **dynamical join** `P ∨ T⁻¹P ∨ ⋯ ∨ T^{-(n-1)}P`, recorded as the observable
`x ↦ (f x, f (T x), …, f (T^{n-1} x))`. -/
def joinIter (T : α → α) (f : α → ι) (n : ℕ) : α → Fin n → ι := fun x i => f (T^[i] x)

omit [MeasurableSpace α] in

/-- The **Shannon entropy** `H_μ(P) = ∑_A -μ(A) log μ(A)` of the finite measurable partition `P`
given by the fibers of `f : α → ι`. -/
noncomputable def partitionEntropy [Fintype ι] (μ : Measure α) (f : α → ι) : ℝ :=
  ∑ i : ι, negMulLog (μ (f ⁻¹' {i})).toReal

/-- The **entropy of `T` relative to the partition `P`**, `h_μ(T, P)`: the Fekete limit of
`H_μ(⋁_{i<n} T^{-i}P) / n`, defined unconditionally as the infimum of that sequence (the two agree
whenever `T` preserves the probability measure `μ` and `P` is measurable, by
`tendsto_partitionEntropy_joinIter_div`). -/
noncomputable def entropyRate [Fintype ι] (T : α → α) (μ : Measure α) (f : α → ι) : ℝ :=
  sInf ((fun n : ℕ => partitionEntropy μ (joinIter T f n) / n) '' Set.Ici 1)

end MeasureTheory
