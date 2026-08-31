/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Challenge.BB61.Saturation
import Challenge.BB61.Floor
import Challenge.BB61.PressureCriterion
import Challenge.BB61.EntropyBudget
import Challenge.BB61.RouteADepth
import Challenge.BB61.Covering
import Challenge.BB61.Criterion
import Challenge.BB61.RouteANormalForm
import Challenge.BB61.RouteAFamily
import Challenge.BB61.RouteA
import Challenge.BB61.GapSqrtThree
import Challenge.ForMathlib.TopologicalPressure

/-!
# The statements of record: Theorems A–E of `paper.pdf`

This is the **trusted statement of record** for `leanprover/comparator`.  Every certified
theorem is stated exactly as the development states it and left with a `sorry`; `Solution.lean`
re-exports the development, and comparator checks that the two agree — constant for constant,
over the whole definitional closure of each statement — and that the development's proofs use
no axiom outside the lane's permitted list.  The development never imports this library.

Nothing is stated in *this* module: each statement lives in the `Challenge/` module mirroring
the module of the development that owns it, with that module's own import list.  This tree is the
editable source; `ChallengeFlat.lean`, generated from it by `scripts/flatten-challenge.py`, states
the same theorems in one Mathlib-only module and is the shape a Palomar submission uses.  That is not
cosmetic.  Comparator compares definitions **by value**, and a definition's elaborated value
records which instance path was taken, so a statement elaborated under a different import set
than the development's can differ from it while meaning the same thing — the Bochner integral
in Theorem A(iii) picks `NormedField.toNormedSpace` in one and `InnerProductSpace.toNormedSpace`
in the other.  For the same reason the auxiliary constants Lean lifts out of a definition
(`Nat.AtLeastTwo` witnesses, `CompactSpace (AddCircle 1)`, `Measurable shiftZ`) are named after
their owner and shared **per module**, so the definitions are repeated one module per owner.

## What is certified, clause by clause

* **Theorem A** — the reduction is an equivalence, and complete.
  * A(i) = Corollary 2.10 — `BB61.QuadSetup.equidistributed_iff_exists_invariant_measure`.
  * A(ii) = Theorem 3.1 — `BB61.QuadSetup.forall_not_equidistributed_iff_exists_trigCertificate`.
  * A(iii) = Corollary 3.2, the pressure bracket that makes the search terminate —
    `MeasureTheory.le_integral_of_partitionPressure_le`.  The `Σ₁` wrapper the paper puts
    around it is prose and is not formalized.
* **Theorem B** — the entropy floor and the pressure machine.
  * B(i) = Theorem 4.1 — `BB61.floor_of_quadratic_unit` (lane `cited-ly`).
  * B(ii) = Theorem 4.2 — `BB61.forall_not_equidistributed_of_partitionPressure_lt`, and its
    machine form Theorem 4.5 — `BB61.forall_not_equidistributed_of_transferBound`.
  * B(iv) = Corollary 4.3, the budget identity `A(α)·h_min(α) = log 2` —
    `BB61.QuadSetup.routeAExponent_mul_hMin`.
  * B(iii), the exact price `inf_a P(ψ_a) = E_H(α)` (Theorem 3.4 and Corollary 3.5), **is**
    formalized — `BB61/Price.lean` and `BB61/PriceCompleteness.lean` — but has no challenge
    module yet, so no config names it.  See `COMPARATOR.md`.
* **Theorem C** — the covering criterion, effective and complete on its range.
  * C(i) = Theorem 5.2 — `BB61.slope_neg_iff` and `BB61.logb_coverTotal_balancedDepth_le` (the
    certified depths), `BB61.QuadSetup.exists_avoided_interval` (the arc), and
    `BB61.QuadSetup.not_equidistributed_of_routeAExponent_lt_one` (10.61 in the strong form).
  * C(ii) = Corollary 5.5 — `BB61.QuadSetup.routeAExponent_lt_one_iff_quadratic`.
  * C(iii) = Theorem 5.4 — `BB61.isPisot_family` (i), `BB61.norm_le_familyConjBound` (ii) and
    `BB61.routeA_family_lt_one` (iii).
* **Theorem D** — the census.  Its formalized instances are certified:
  `BB61.routeA_two_add_sqrt5` and `BB61.two_add_sqrt5_not_equidistributed` at `2 + √5`, and
  `BB61.GapThree.problem_10_61_two_add_sqrt3_axiom_free` (gap certificate, no cited axiom) and
  `BB61.problem_10_61_two_add_sqrt3` (pressure certificate, lane `cited-ly`) at `2 + √3`.  The
  count "24 of 42" is a table, not a Lean statement.
* **Theorem E** — the lower bounds of Section 9.  Theorem 9.1 **is** formalized
  (`BB61/LowerBound.lean`), as is Theorem E's inference and arithmetic from a `FlatPool`
  hypothesis (`BB61/TheoremE.lean`); no challenge module has been written for either yet, so no
  statement of them appears below.  The pools themselves are numerical and are not in Lean.
  See `COMPARATOR.md`.

## The lanes

`comparator/std3.json` certifies the seventeen statements provable from Lean's three standard
axioms alone.  `comparator/cited-ly.json` certifies the two whose proofs additionally consume
`LY.entropyRate_floor` ([You82] Thm 4.4 at `d = 2`, [LY85] II, [BPS99]).  Splitting them is the
point: permitting the cited axiom in one lane must not weaken the guarantee in the other.
`*-flat.json` are the same two lanes against `ChallengeFlat`.  Only the `std3` lanes could ever
be submitted to the Palomar registry, which permits no axiom beyond the standard three.
-/
