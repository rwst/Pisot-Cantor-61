/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Challenge.ForMathlib.KolmogorovSinai

/-!
# Challenge: pressure relative to a partition, and **Theorem A(iii)**

The definitions of `ForMathlib/Dynamics/TopologicalPressure.lean`, and the bracket of
Corollary 3.2 that makes a certificate search terminate.  The `Σ₁` wrapper the paper puts
around it is prose and is not formalized.
-/

open Filter Topology MeasureTheory
open scoped ENNReal

namespace Dynamics

open Real MeasureTheory ExpGrowth

variable {α ι : Type*} [MeasurableSpace α]

/-- The **cell weight** `exp (sup_A S_n φ)` of the cell `A` of `⋁_{i<n} T^{-i}P` indexed by the word
`w`, as an element of `ℝ≥0∞`.  Taking the supremum in `ℝ≥0∞` rather than in `ℝ` makes the empty
cell weigh `0` — the right convention — and needs no boundedness hypothesis. -/
noncomputable def cellWeight [Fintype ι] (T : α → α) (φ : α → ℝ) (f : α → ι) (n : ℕ)
    (w : Fin n → ι) : ℝ≥0∞ :=
  ⨆ x ∈ joinIter T f n ⁻¹' {w}, ENNReal.ofReal (exp (birkhoffSum T φ n x))

/-- The **`n`-th partition sum** (partition function)
`Z_n(φ, P) = ∑_{A ∈ ⋁_{i<n} T^{-i}P} exp (sup_A S_n φ)`. -/
noncomputable def partitionSum [Fintype ι] (T : α → α) (φ : α → ℝ) (f : α → ι) (n : ℕ) : ℝ≥0∞ :=
  ∑ w : Fin n → ι, cellWeight T φ f n w

/-- The **pressure of `φ` relative to the partition `P`**,
`P(T, φ, P) = limsup_n (1/n) log Z_n(φ, P)`.

For a symbolic system `ι^ℕ` (or `ι^ℤ`) with `T` the shift and `P` the time-zero coordinate
partition, this is the topological pressure of `φ`; in general it is the pressure computed along
`P`, which is what `MeasureTheory.entropyRate_add_integral_le_partitionPressure` bounds. -/
noncomputable def partitionPressure [Fintype ι] (T : α → α) (φ : α → ℝ) (f : α → ι) : EReal :=
  expGrowthSup (partitionSum T φ f)

end Dynamics

namespace MeasureTheory

open Real Dynamics ExpGrowth

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {T : α → α} {φ : α → ℝ}

/-- **Theorem A(iii)** (Corollary 3.2, the bracket).  For `β > 0` the pressure of `-β g`
bounds `∫ g ∂μ` from below over every invariant `μ`, which is what makes a search for a
positive lower bound on `inf_μ ∫ g dμ` terminate. -/
theorem le_integral_of_partitionPressure_le [Fintype ι] [IsProbabilityMeasure μ]
    (hT : MeasurePreserving T μ μ) {f : α → ι} (hf : ∀ i, MeasurableSet (f ⁻¹' {i}))
    {g : α → ℝ} (hg : Integrable g μ) {D : ℝ} (hD : ∀ x, D ≤ g x) {β : ℝ} (hβ : 0 < β) {c : ℝ}
    (h : partitionPressure T (fun x => -(β * g x)) f ≤ (c : EReal)) :
    -c / β ≤ ∫ x, g x ∂μ := sorry

end MeasureTheory
