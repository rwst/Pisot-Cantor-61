/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Asymptotics.ExpGrowth
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Subadditive
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Star
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Order.Filter.AtTopBot.Field
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# The statements of record: Theorems A-E of `paper.pdf`

Flat form: a single module whose transitive import closure is Mathlib and Lean core only, as
`palomar-registry.org` requires of a Challenge.  Each former `Challenge/*` module becomes an
anonymous `section`, which keeps its `open`s and `variable`s scoped exactly as the module
boundary did, without affecting any declaration name.
-/

section -- Challenge/ForMathlib/ModOne.lean

/-!
# Challenge: uniform distribution modulo one (`ForMathlib/Analysis/Equidistribution/ModOne.lean`)
-/

open scoped Topology

/--
A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed on
an interval `[a, b]` if for every subinterval `[c, d]` of `[a, b]` we have
`lim_{n→ ∞} |{s_1, ..., s_n} ∩ [c, d]| / n = (d - c)/(b-a)`
-/
def IsEquidistributed (a b : ℝ) (s : ℕ → ℝ) : Prop :=
  ∀ c d, c ≤ d → Set.Icc c d ⊆ Set.Icc a b →
  Filter.atTop.Tendsto (fun n => ((Finset.range n).filter
    fun m => s m ∈ Set.Icc c d).card / (n : ℝ)) (𝓝 <| (d - c) / (b - a))

/--
A sequence `(s_1, s_2, s_3, ...)` of real numbers is said to be equidistributed
modulo 1 or uniformly distributed modulo 1 if the sequence of the fractional parts of
`a_n`, denoted by `(a_n)` or by `a_n − ⌊a_n⌋`, is equidistributed in the interval `[0, 1]`.
-/
def IsEquidistributedModuloOne (s : ℕ → ℝ) : Prop :=
  IsEquidistributed 0 1 (fun n => Int.fract (s n))

end -- Challenge/ForMathlib/ModOne.lean

section -- Challenge/ForMathlib/PisotNumber.lean

/-!
# Challenge: Pisot numbers (`ForMathlib/NumberTheory/PisotNumber.lean`)
-/

open Polynomial

/-- A **Pisot–Vijayaraghavan number** is a real algebraic integer `θ > 1` all of
whose other conjugates lie strictly inside the complex unit disc: every root in
`ℂ` of the minimal polynomial of `θ` over `ℚ`, except `θ` itself, has
modulus `< 1`. -/
def IsPisot (θ : ℝ) : Prop :=
  1 < θ ∧ IsIntegral ℤ θ ∧ ∀ z ∈ (minpoly ℚ θ).aroots ℂ, z ≠ (θ : ℂ) → ‖z‖ < 1

end -- Challenge/ForMathlib/PisotNumber.lean

section -- Challenge/ForMathlib/KolmogorovSinai.lean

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

end -- Challenge/ForMathlib/KolmogorovSinai.lean

section -- Challenge/ForMathlib/TopologicalPressure.lean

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

end -- Challenge/ForMathlib/TopologicalPressure.lean

section -- Challenge/ForMathlib/PathGrowth.lean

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

end -- Challenge/ForMathlib/PathGrowth.lean

section -- Challenge/ForMathlib/PressureTransfer.lean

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

end -- Challenge/ForMathlib/PressureTransfer.lean

section -- Challenge/BB61/Defs.lean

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

end -- Challenge/BB61/Defs.lean

section -- Challenge/BB61/RouteAConstants.lean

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

end -- Challenge/BB61/RouteAConstants.lean

section -- Challenge/BB61/Invariant.lean

/-!
# Challenge: push-forward of bundled probability measures (`BB61/Invariant.lean`)
-/

namespace BB61

open MeasureTheory Filter Topology BoundedContinuousFunction
open scoped ENNReal NNReal

section PMap

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
  [MeasurableSpace Ω'] [TopologicalSpace Ω'] [BorelSpace Ω']

/-- Push-forward along a measurable map, on bundled probability measures. -/
noncomputable def pmap {g : Ω → Ω'} (_hg : Measurable g) (ν : ProbabilityMeasure Ω) :
    ProbabilityMeasure Ω' := ν.map g

end PMap

end BB61

end -- Challenge/BB61/Invariant.lean

section -- Challenge/BB61/Factor.lean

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

end -- Challenge/BB61/Factor.lean

section -- Challenge/BB61/Certificate.lean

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

end -- Challenge/BB61/Certificate.lean

section -- Challenge/BB61/Saturation.lean

/-!
# Challenge: **Theorem A(i)** and **Theorem A(ii)**

Corollary 2.10 — the reduction of Problem 10.61 to the invariant measures of the full two-shift
is an *equivalence* — and Theorem 3.1: every true instance has a finite trigonometric
certificate.
-/

namespace BB61

open MeasureTheory Filter Topology BoundedContinuousFunction

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem A(i)** (Corollary 2.10).  There is a `ξ ∈ C(α)` with `(ξ αⁿ)` uniformly
distributed modulo one **iff** the full `2`-shift carries a `σ`-invariant Borel probability
measure `μ` with `F_*μ = Leb_𝕋`. -/
theorem equidistributed_iff_exists_invariant_measure :
    (∃ ξ ∈ cantorSet P.α, IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n)
      ↔ ∃ μ : Measure Shift, IsProbabilityMeasure μ ∧ Measure.map shiftZ μ = μ ∧
        Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) := sorry

/-- **Theorem A(ii)** (Theorem 3.1, completeness).  10.61 holds at `α` **iff** a finite
certificate witnesses it: a mean-zero real trigonometric polynomial `G` on `𝕋` and a `c > 0`
with `∫ G ∘ F dμ ≥ c` for every `σ`-invariant `μ`. -/
theorem forall_not_equidistributed_iff_exists_trigCertificate :
    (∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n)
      ↔ ∃ (H : Finset ℤ) (a : ℤ → ℂ) (c : ℝ), (0 : ℤ) ∉ H ∧ 0 < c ∧
        ∫ z, trigPoly H a z ∂(volume : Measure (AddCircle (1 : ℝ))) = 0 ∧
        ∀ μ ∈ invMeasures, c ≤ ∫ ω, trigPoly H a (P.fMap ω) ∂(μ : Measure Shift) := sorry

end QuadSetup

end BB61

end -- Challenge/BB61/Saturation.lean

section -- Challenge/BB61/PressureCriterion.lean

/-!
# Challenge: the coordinate partition, and **Theorem B(ii)** (Theorems 4.2 and 4.5)
-/

namespace BB61

open MeasureTheory Dynamics PathGrowth

/-- The **time-zero coordinate partition** of `Shift = ℤ → Bool`: the two cells `{ω | ω 0 = false}`
and `{ω | ω 0 = true}`.  Its dynamical joins `⋁_{i<n} σ^{-i}P` are the cylinders on the coordinate
window `[0, n)`, so `Dynamics.partitionPressure shiftZ ψ coordPartition` is the topological
pressure of `ψ` computed over cylinders — the quantity every pressure machine of M3/M4 computes. -/
def coordPartition : Shift → Bool := fun ω => ω 0

/-- **Theorem B(ii)** (Theorem 4.2, the pressure criterion).  A bounded measurable potential
that every counterexample measure annihilates, an entropy floor for those measures, and a
pressure below the floor, prove 10.61 at `α`. -/
theorem forall_not_equidistributed_of_partitionPressure_lt (P : QuadSetup) {hmin C : ℝ}
    {ψ : Shift → ℝ} (hmeas : Measurable ψ) (hC : ∀ ω, |ψ ω| ≤ C)
    (hann : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) → ∫ ω, ψ ω ∂μ = 0)
    (hfloor : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) →
      hmin ≤ entropyRate shiftZ μ coordPartition)
    (hpress : partitionPressure shiftZ ψ coordPartition < (hmin : EReal)) :
    ∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n := sorry

/-- **Theorem B(ii), machine form** (Theorem 4.5): a bounded Borel potential, a transfer bound
for it on a finite state set, an integer vector certificate `b·(Mv) ≤ a·v`, the Lebesgue mean
`m` and the floor `h_min`, with `log(a/b) - m < h_min`. -/
theorem forall_not_equidistributed_of_transferBound (P : QuadSetup) {V : Type*}
    [Fintype V] [DecidableEq V] {g : Shift → ℝ} (hmeas : Measurable g) {Cg : ℝ}
    (hCg : ∀ ω, |g ω| ≤ Cg) (B : TransferBound shiftZ g coordPartition V) {a b : ℕ}
    (hb : 0 < b) (ha : 0 < a) (v : V → ℕ) (hv : ∀ q, 1 ≤ v q)
    (hcert : ∀ q, b * ∑ e ∈ outEdges (detE B.tgt) q, B.weight e.1 e.2.1 * v e.2.2 ≤ a * v q)
    {m hmin : ℝ}
    (hann : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) → ∫ ω, g ω ∂μ = m)
    (hfloor : ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) →
      hmin ≤ entropyRate shiftZ μ coordPartition)
    (hlt : Real.log ((a : ℝ) / b) - m < hmin) :
    ∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n := sorry

end BB61

end -- Challenge/BB61/PressureCriterion.lean

section -- Challenge/CITED/LedrappierYoung.lean

/-!
# Challenge: the Ledrappier–Young floor constant (`CITED/LedrappierYoung.lean`)

`LY.hMin` is repeated because Theorem B(iv) mentions it.  The cited axiom
`LY.entropyRate_floor` is repeated because `comparator/cited-ly.json` **permits** it: a
permitted axiom is looked up in the challenge environment too, so the challenge has to pin down
exactly which statement the lane is allowed to assume.
-/

namespace LY

open MeasureTheory BB61

/-- `h_min(α) = (1/log α + 1/log(1/ρ))⁻¹` at degree two, with `ρ = |β|` the conjugate modulus.
For a unit this is `½ log α` (`hMin_eq_of_unit`). -/
noncomputable def hMin (P : QuadSetup) : ℝ :=
  (1 / Real.log P.α + 1 / Real.log (1 / |P.β|))⁻¹

/-- **The entropy floor** (`note-1061-M3.html` Theorem 11, quadratic-unit case; [You82] Thm 4.4,
[LY85] II, [BPS99]).

A `σ`-invariant Borel probability measure on the full `2`-shift whose push-forward under the
factor map `F` of `BB61/Factor.lean` is Lebesgue measure on the circle has entropy at least
`h_min(α)`, relative to the time-zero coordinate partition.

Recorded as a cited `axiom`.  The M1 coding, ergodic decomposition, affinity of entropy, the
factor inequality and the Kolmogorov–Sinai generator theorem are folded into the citation
(module doc, items 1–5); `α` is required to be a quadratic **unit** because that is what makes
`M̄` an automorphism, which the hyperbolic dimension theory needs. -/
axiom entropyRate_floor (P : QuadSetup) (hα : 2 < P.α) (hunit : P.b = 1 ∨ P.b = -1)
    (μ : Measure Shift) [IsProbabilityMeasure μ]
    (hinv : Measure.map shiftZ μ = μ)
    (hmap : Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ)))) :
    hMin P ≤ entropyRate shiftZ μ coordPartition

end LY

end -- Challenge/CITED/LedrappierYoung.lean

section -- Challenge/BB61/Floor.lean

/-!
# Challenge: **Theorem B(i)**, and **Theorem D** at `2 + √3` by the pressure certificate

Both statements of the `cited-ly` lane: their proofs consume the cited axiom
`LY.entropyRate_floor` ([You82] Thm 4.4 at `d = 2`, [LY85] II, [BPS99]).
-/

namespace BB61

open MeasureTheory Dynamics

/-- **Theorem B(i)** (Theorem 4.1, the entropy floor).  At a quadratic **unit** `α > 2`, every
`σ`-invariant measure pushing to Lebesgue has entropy at least `h_min(α) = ½ log α`. -/
theorem floor_of_quadratic_unit (P : QuadSetup) (hα : 2 < P.α) (hunit : P.b = 1 ∨ P.b = -1) :
    ∀ μ : Measure Shift, IsProbabilityMeasure μ → Measure.map shiftZ μ = μ →
      Measure.map P.fMap μ = (volume : Measure (AddCircle (1 : ℝ))) →
      Real.log P.α / 2 ≤ entropyRate shiftZ μ coordPartition := sorry

/-- **Theorem D** at `α = 2 + √3`, by the pressure certificate. -/
theorem problem_10_61_two_add_sqrt3 :
    ∀ ξ ∈ cantorSet (2 + Real.sqrt 3),
      ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * (2 + Real.sqrt 3) ^ n := sorry

end BB61

end -- Challenge/BB61/Floor.lean

section -- Challenge/BB61/Criterion.lean

/-!
# Challenge: the Route A exponent, and **Theorem C(i)** (Theorem 5.2(iv))
-/

namespace BB61

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem C(i)** (Theorem 5.2(iv)).  Problem 10.61 holds at every **quadratic** setup with
`A(α) < 1`.  The note states Theorem C(i) for a Pisot number of any degree `d ≥ 2`; this is the
degree-two case, and the only form proved.  It is the sole statement here that turns
`A(α) < 1` into non-equidistribution, so the arbitrary-degree results of Theorem C(iii) stop
short of Problem 10.61. -/
theorem not_equidistributed_of_routeAExponent_lt_one
    (hβ : P.β ≠ 0) (h : P.routeAExponent < 1) :
    ∀ ξ ∈ cantorSet P.α, ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * P.α ^ n := sorry

end QuadSetup

end BB61

end -- Challenge/BB61/Criterion.lean

section -- Challenge/BB61/EntropyBudget.lean

/-!
# Challenge: **Theorem B(iv)** (Corollary 4.3, the budget identity)
-/

namespace BB61

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem B(iv)** (Corollary 4.3).  `A(α) · h_min(α) = log 2`: the Route A exponent and
the Ledrappier–Young floor are reciprocal, up to the factor `log 2`. -/
theorem routeAExponent_mul_hMin (hβ : P.β ≠ 0) :
    P.routeAExponent * LY.hMin P = Real.log 2 := sorry

end QuadSetup

end BB61

end -- Challenge/BB61/EntropyBudget.lean

section -- Challenge/BB61/RouteANormalForm.lean

/-!
# Challenge: the normal-form coordinate, and **Theorem C(ii)** (Corollary 5.5)
-/

noncomputable section

namespace BB61

open Filter Topology

namespace QuadSetup

variable (P : QuadSetup)

/-- **Theorem C(ii)** (Corollary 5.5, the complete quadratic answer).
`A(α) < 1 ↔ (log₂ α - 1)(log₂(α/|b|) - 1) > 1`, with `|b| = |N(α)|` the norm. -/
theorem routeAExponent_lt_one_iff_quadratic (hb : P.b ≠ 0) :
    P.routeAExponent < 1 ↔
      1 < (P.logAlpha - 1) * (P.logAlpha - Real.logb 2 |(P.b : ℝ)| - 1) := sorry

end QuadSetup

end BB61

end

end -- Challenge/BB61/RouteANormalForm.lean

section -- Challenge/BB61/RouteADepth.lean

/-!
# Challenge: the balanced depth, and **Theorem C(i)** (Theorem 5.2(i))
-/

noncomputable section

namespace BB61

open Filter Topology

variable {α ρ C L R : ℝ}

/-- **Theorem C(i)**, the hinge of Theorem 5.2(i): the depth slope is negative exactly under
the normal form of Proposition 5.1. -/
theorem slope_neg_iff {L R : ℝ} (hR : 0 < R) :
    1 + L / R - L < 0 ↔ 1 < (L - 1) * (R - 1) := sorry

/-- **The balanced depth** `M' = ⌈M·L/R⌉` of Theorem 2(i): the window is truncated exactly
deep enough that its error matches the Cantor error `α^{-M}`. -/
def balancedDepth (L R : ℝ) (M : ℕ) : ℕ := ⌈(M : ℝ) * L / R⌉₊

/-- **Theorem C(i)** (Theorem 5.2(i), certified depths).  At the balanced depth
`M' = ⌈M·L/R⌉`, `log₂ T ≤ 1 + log₂(1 + C/(1-ρ)) + M·(1 - (L-1)(R-1))/R`. -/
theorem logb_coverTotal_balancedDepth_le (hα : (2 : ℝ) ^ L = α) (hρ : (2 : ℝ) ^ (-R) = ρ)
    (hL : 0 < L) (hR : 0 < R) (hC : 0 ≤ C) (M : ℕ) :
    Real.logb 2 (coverTotal α ρ C M (balancedDepth L R M))
      ≤ 1 + Real.logb 2 (1 + C / (1 - ρ))
        + (M : ℝ) * ((1 - (L - 1) * (R - 1)) / R) := sorry

end BB61

end

end -- Challenge/BB61/RouteADepth.lean

section -- Challenge/BB61/Covering.lean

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

end -- Challenge/BB61/Covering.lean

section -- Challenge/BB61/RouteA.lean

/-!
# Challenge: **Theorem D** at `α = 2 + √5`
-/

namespace BB61

/-- **Theorem D** at `α = 2 + √5`: 10.61 holds there in the strong form — one explicit open
interval `J ⊆ (0,1)`, uniform in `ξ ∈ C(α)` and in `n`, that every orbit misses. -/
theorem routeA_two_add_sqrt5 :
    ∃ x r : ℝ, 0 < r ∧ Set.Ioo (x - r) (x + r) ⊆ Set.Ioo 0 1 ∧
      ∀ ξ ∈ cantorSet (2 + Real.sqrt 5), ∀ n : ℕ,
        Int.fract (ξ * (2 + Real.sqrt 5) ^ n) ∉ Set.Ioo (x - r) (x + r) := sorry

/-- **Theorem D** at `α = 2 + √5`: Problem 10.61 itself. -/
theorem two_add_sqrt5_not_equidistributed
    (ξ : ℝ) (hξ : ξ ∈ cantorSet (2 + Real.sqrt 5)) :
    ¬ IsEquidistributedModuloOne (fun n : ℕ => ξ * (2 + Real.sqrt 5) ^ n) := sorry

end BB61

end -- Challenge/BB61/RouteA.lean

section -- Challenge/BB61/GapSqrtThree.lean

/-!
# Challenge: **Theorem D** at `α = 2 + √3`, axiom-free

The confinement-gap certificate: unlike `Challenge/BB61/Floor.lean`'s pressure route, this one
consumes no cited axiom, so it sits in the `std3` lane.
-/

noncomputable section

namespace BB61

namespace GapThree

/-- **Theorem D** at `α = 2 + √3`, by the confinement-gap certificate. -/
theorem problem_10_61_two_add_sqrt3_axiom_free :
    ∀ ξ ∈ cantorSet (2 + Real.sqrt 3),
      ¬ IsEquidistributedModuloOne fun n : ℕ => ξ * (2 + Real.sqrt 3) ^ n := sorry

end GapThree

end BB61

end

end -- Challenge/BB61/GapSqrtThree.lean

section -- Challenge/BB61/RouteAFamily.lean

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

end -- Challenge/BB61/RouteAFamily.lean
