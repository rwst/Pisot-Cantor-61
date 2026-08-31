# Certifying Theorems A–E with `leanprover/comparator`

`lake test` runs [`leanprover/comparator`](https://github.com/leanprover/comparator) over
`comparator/*.json`.  For every theorem named in a config it checks three things:

1. the statement in `Solution` is **the same statement** as in `Challenge` — compared constant
   by constant over the whole definitional closure, definitions by value, not just by name;
2. the `Solution` proof uses **no axiom** outside that config's `permitted_axioms`;
3. the resulting environment is **re-accepted by the Lean kernel**.

The trusted statement of record comes in **two shapes stating the same theorems**.
`Challenge.lean` and the modules under `Challenge/` are the editable source: one module per
module of the development that owns a compared declaration.  `ChallengeFlat.lean` is generated
from that tree by `scripts/flatten-challenge.py` and is a **single module importing only
Mathlib** — the shape the Palomar registry requires.  Every theorem in either is `sorry`-proved.
`Solution.lean` re-exports the development.  No challenge library is a `@[default_target]`, and
the development never imports any of them — plain `lake build` is unaffected.

## Running it

```sh
lake build comparator lean4export   # once
lake test                           # all four configs
lake test -- comparator/std3.json   # one config
```

`landrun` must be on `PATH` (Linux/Landlock only; it is what sandboxes the solution build):

```sh
git clone https://github.com/Zouuup/landrun && cd landrun
go build -o ~/.local/bin/landrun cmd/landrun/main.go
```

Each binary is overridable via `COMPARATOR_BIN`, `COMPARATOR_LEAN4EXPORT`,
`COMPARATOR_LANDRUN`.

## The four configs: two axiom lanes × two challenge shapes

| config | challenge | theorems | axioms permitted |
| --- | --- | --- | --- |
| `comparator/std3.json` | `Challenge` | 17 | `propext`, `Quot.sound`, `Classical.choice` |
| `comparator/cited-ly.json` | `Challenge` | 2 | the three above **plus** `LY.entropyRate_floor` |
| `comparator/std3-flat.json` | `ChallengeFlat` | 17 | `propext`, `Quot.sound`, `Classical.choice` |
| `comparator/cited-ly-flat.json` | `ChallengeFlat` | 2 | the three above **plus** `LY.entropyRate_floor` |

All four pass.  The flat pair is what a Palomar submission uses; the per-module pair is what a
human edits, and it is the input to the generator.  Keeping both honest is cheap — regenerate and
re-run — and it is the only way to notice that an edit has re-broken the flat shape.

The axiom split is the point.  `LY.entropyRate_floor` is the paper's one cited input (Theorem 4.1;
[You82] Thm 4.4 at `d = 2`, [LY85] II, [BPS99]); permitting it in one lane must not weaken the
guarantee in the other.  Only `BB61.floor_of_quadratic_unit` (Theorem B(i)) and
`BB61.problem_10_61_two_add_sqrt3` (Theorem D at `2 + √3` by the pressure certificate) consume
it — the gap certificate at the same `α`,
`BB61.GapThree.problem_10_61_two_add_sqrt3_axiom_free`, does not, and sits in the `std3` lane.

The repository's two other cited axioms appear in neither lane.
`Koksma.abs_average_sub_integral_le` is consumed only by `BB61/DiscrepancyFloor.lean`, which no
lettered theorem needs.  `Walters.partitionPressure_le_measurePressure`
(`CITED/WaltersVariationalPrinciple.lean`) is the hard half of the variational principle, and is
consumed only by `BB61/PriceCompleteness.lean` — see the section on B(iii) below for why it has
no lane yet.

## What is and is not certified

| paper | Lean identifier | lane |
| --- | --- | --- |
| A(i) — Cor. 2.10 | `BB61.QuadSetup.equidistributed_iff_exists_invariant_measure` | std3 |
| A(ii) — Thm 3.1 | `BB61.QuadSetup.forall_not_equidistributed_iff_exists_trigCertificate` | std3 |
| A(iii) — Cor. 3.2 (the bracket) | `MeasureTheory.le_integral_of_partitionPressure_le` | std3 |
| B(i) — Thm 4.1 | `BB61.floor_of_quadratic_unit` | cited-ly |
| B(ii) — Thm 4.2 | `BB61.forall_not_equidistributed_of_partitionPressure_lt` | std3 |
| B(ii) — Thm 4.5 | `BB61.forall_not_equidistributed_of_transferBound` | std3 |
| B(iv) — Cor. 4.3 | `BB61.QuadSetup.routeAExponent_mul_hMin` | std3 |
| C(i) — Thm 5.2(i) | `BB61.slope_neg_iff`, `BB61.logb_coverTotal_balancedDepth_le` | std3 |
| C(i) — Thm 5.2(ii) | `BB61.QuadSetup.exists_avoided_interval` | std3 |
| C(i) — Thm 5.2(iv) | `BB61.QuadSetup.not_equidistributed_of_routeAExponent_lt_one` | std3 |
| C(ii) — Cor. 5.5 | `BB61.QuadSetup.routeAExponent_lt_one_iff_quadratic` | std3 |
| C(iii) — Thm 5.4(i) | `BB61.isPisot_family` | std3 |
| C(iii) — Thm 5.4(ii) | `BB61.norm_le_familyConjBound` | std3 |
| C(iii) — Thm 5.4(iii) | `BB61.routeA_family_lt_one` | std3 |
| D at `2 + √5` | `BB61.routeA_two_add_sqrt5`, `BB61.two_add_sqrt5_not_equidistributed` | std3 |
| D at `2 + √3`, gap | `BB61.GapThree.problem_10_61_two_add_sqrt3_axiom_free` | std3 |
| D at `2 + √3`, pressure | `BB61.problem_10_61_two_add_sqrt3` | cited-ly |

Two things the paper states are **not** in Lean at all, so no lane can mention them:

* **Theorem D's census** — "24 of the 42", the count itself.  Its four formalized instances
  are certified above; the table is not a Lean statement.
* **The pools of Theorem E** — the mixtures of memory-`12` Markov measures whose linear programs
  produce `E_64(1+√2) ≥ 0.677497` and its two siblings.  Each is a stationary chain on `4096`
  states whose `Φ_h` are infinite series evaluated to `10⁻¹³`; reproducing that inside the kernel
  with rigorous enclosures is a project of its own, and `native_decide` is barred here anyway:
  a permitted axiom must have the same type in the `Challenge`, which `Lean.ofReduceBool` cannot
  be given.

The `Σ₁` wrapper of Corollary 3.2 is likewise prose; what is certified is the pressure bracket
it runs on.

## B(iii), Theorem 9.1 and Theorem E: in the repository, not yet in a lane

**These were formalized on 2026-08-30, after the lanes above were set up, and extracted here the
same day.**  They build and their axiom layering is exactly the corpus's; they are absent from
all four configs only because no `Challenge/` modules have been written for them yet.  `paper.pdf`
is current: its Appendix B lists them as formalized, and its item (h) records that Theorem E is
formalized as the implication it is.  Six files carry them:

| file | what it adds | axioms |
| --- | --- | --- |
| `ForMathlib/Dynamics/EntropySemicontinuity.lean` | `entropyRate` is concave (binary and finite mixtures) and, for a clopen partition, upper semicontinuous in `μ` | std3 |
| `BB61/Price.lean` | `iInf_measurePressure_eq_priceEntropy` — **B(iii) with `sup_μ(h(μ)+∫ψ_a dμ)` in place of `P(ψ_a)`**; `priceEntropy_le_iInf_partitionPressure` — the easy half of the printed form | std3 |
| `CITED/WaltersVariationalPrinciple.lean` | `Walters.partitionPressure_le_measurePressure` — the **hard half only** of the variational principle ([Wal82] Thm 9.10); the Jensen half is proved | **this repository's third cited axiom** |
| `BB61/PriceCompleteness.lean` | `iInf_partitionPressure_eq_priceEntropy` (Thm 3.4 as printed), `problem_10_61_tfae` (Cor. 3.5), `entDegree_le_flatDegree` | + Walters; the TFAE also + `LY.entropyRate_floor` |
| `BB61/LowerBound.lean` | `FlatPool`, `FlatPool.entropy_le_priceEntropy` — **Theorem 9.1**; the degradation clause; `forall_le_floor_lt_partitionPressure` | std3 |
| `BB61/TheoremE.lean` | the three `QuadSetup`s, the three inequalities `½ log α < c`, and `theoremE_*` | std3 |

Three consequences for the lane structure.  Each new statement needs a `Challenge/` module
mirroring its development module, under the rules of the next section; that work is what is
outstanding, not the mathematics.

1. **Theorem 9.1 and everything downstream of it is `std3`** and belongs in
   `comparator/std3.json`.  The "no certificate of degree `≤ H₀`" consumer runs on
   `priceEntropy_le_iInf_partitionPressure`, whose only ingredient is the *Jensen* half of the
   variational principle — a theorem of `ForMathlib/Dynamics/TopologicalPressure.lean` — so
   neither `LY.entropyRate_floor` nor `Walters.partitionPressure_le_measurePressure` is reached.  The measure-side half of B(iii),
   `iInf_measurePressure_eq_priceEntropy`, is `std3` for the same reason.
2. **The printed B(iii) and Corollary 3.5 need a third lane.**  By the rule that governs the
   `LY` split, permitting `Walters.partitionPressure_le_measurePressure` must not weaken the other
   lanes, so `iInf_partitionPressure_eq_priceEntropy` belongs in a `cited-walters` config and
   `problem_10_61_tfae`, which consumes both citations, in one permitting `LY` and `Walters`
   together.  As with `LY`, the axiom would have to be declared verbatim in
   `Challenge/CITED/WaltersVariationalPrinciple.lean` or `lean4export` panics.
3. **Theorem E's Lean statements are implications, and a lane would certify them as such.**
   `theoremE_onePlusSqrt2` takes a `BB61.FlatPool onePlusSqrt2 (Finset.Icc 1 64)` — a structure
   carrying the measures, the convex weights and the flatness `∑ⱼ λⱼ Φ_h(νⱼ) = 0` — together
   with `0.677497 ≤ pool.entropy`, and concludes that no potential of any degree `≤ 64` has
   pressure below `½ log α`.  What is proved is the inference and the arithmetic; the pool is
   the hypothesis (see the bullet above).  `theoremE_onePlusSqrt2_approx` is the same on the
   `ε`-flat data the linear programs actually produce, concluding `‖a‖₁ > 2·10⁷`.  A reader of
   the table above must not read such a row as an unconditional theorem, which is why they are
   listed here rather than there.

## Why the flat challenge needs the development's help

Comparator compares **definitions by value**, and does *not* quotient by proof irrelevance.  A
challenge that merely means the same thing is rejected.  Flattening 22 modules into one broke
exactly two things, both of them cured on the *development* side rather than the challenge side.

1. *Elaboration is import-sensitive.*  A definition's value records which instance path was
   taken.  A flat challenge has all 80 imports in scope at once, so Theorem A(iii) elaborated its
   Bochner integral through `InnerProductSpace.toNormedSpace` where the development took
   `NormedField.toNormedSpace` — same meaning, different term, rejected.  The culprit is
   `Mathlib.Analysis.Fourier.AddCircle`, which Theorem A(ii) needs and which the flat file cannot
   avoid; `Mathlib.Analysis.InnerProductSpace.Basic` is the minimal import that flips the choice.
   **Fix:** `ForMathlib/Dynamics/TopologicalPressure.lean` imports it too, for no other reason,
   with a comment saying so.  Adding an import to the development is the only lever here — the
   flat file's import set is forced.
2. *The auxiliary-proof cache is module-local.*  Writing a real numeral `≥ 2` inside a
   **definition** forces `instOfNatAtLeastTwo`, whose `Nat.AtLeastTwo` argument is a proposition;
   Lean lifts it into `<owner>._proof_<n>`.  Within one module the first owner's copy is reused;
   across modules it never is — `RouteANormalForm → RouteADepth → RouteAFamily` is a straight
   import chain and each link still minted its own byte-identical `(1+1).AtLeastTwo`.  So four
   development modules owned four copies while the flat file owns one, and three definitions
   disagreed.  **Fix:** `BB61/RouteAConstants.lean` now owns all four numeral-bearing definitions
   of the compared closure — `routeAExponent`, `logAlpha`, `coverTotal`, `familyConjBound`, in
   that order — so both environments mint exactly one witness and name it
   `BB61.QuadSetup.routeAExponent._proof_1`.

The rule this leaves behind: **a definition in the compared closure whose body mentions a real
numeral `≥ 2` must live in the same module as every other such definition, and first among them
must be the one that comes first in the flat file.**  Note that a numeral in a *theorem's type*
is harmless — `abstractNestedProofs` skips theorems, so the instance stays inline.  Only
definition bodies are affected.

Two further traps, for anyone extending this:

* **Statements that mention a proof.**  Comparator walks into a theorem constant that appears
  in a compared type and demands the *proof* match too.  The bundled form of Theorem A(i),
  `equidistributed_iff_exists_invariant`, mentions `P.measurable_fMap` and would drag in
  fifteen more theorems' proofs; the unbundled `Measure.map` form certified here mentions only
  definitions.  (`BB61.continuous_shiftZ`, reached through `invMeasures`, is the one theorem
  that does have to be repeated — a two-line term proof.)
* **Private names carry the module name.**  `familyQuad`'s field proofs use two `private`
  lemmas of `BB61/RouteAFamily.lean`, whose mangled names embed `BB61.RouteAFamily`; no
  challenge module can reproduce them.  That is why Theorem C(iii) is certified through
  `routeA_family_lt_one` (the ingredient) composed with C(i), rather than through
  `familyQuad_not_equidistributed`.

## Submitting to the Palomar registry

[`palomar-registry.org`](https://palomar-registry.org/statement) indexes comparator-verified
formalizations.  Its rules, from `PalomarPolicy`'s `CONTRIBUTING.md` and `docs/specification.md`,
constrain this repository in four ways.

1. **One configuration is one submission is one registry entry.**  "If a repository/commit
   contains twelve different configuration files, submit it twelve times with twelve different
   paths."  A single configuration naming many theorems stays one entry.  The Comparator path is
   selected explicitly at submission and a later version must keep the same path.
2. **`permitted_axioms` may contain only `propext`, `Quot.sound` and `Classical.choice`**, and a
   solution declaration may not depend on a custom axiom at all.  **The `cited-ly` lanes are
   therefore not submittable**, and neither would a `cited-walters` lane be; the axiom split is a
   local device.  Only `std3-flat.json` is a candidate.  Conditional results are expected to
   carry their hypotheses as theorem parameters rather than as axioms — which is exactly the
   shape of Theorem E's `FlatPool`.
3. **The Challenge is one file whose transitive import closure is Lean core and Mathlib only**
   (Tau Ceti and CSLib are also permitted, with a warning).  "No other project-specific source
   may occur in the Challenge's transitive import closure. Recursive imports are treated exactly
   like direct imports."  Hence `ChallengeFlat.lean`.  Hard limit 1,000 lines and 100 KiB; a
   mechanical *warning* above 300 lines or 32 KiB.  At 903 lines and 33 KiB the flat file clears
   the limit and trips both warnings.
4. **`formalization.yaml` is required and is not yet written.**  Mandatory: `project.name`,
   `project.description` (the public abstract), `project.authors`, `project.license` (exactly the
   SPDX id detected from `LICENSE`, here `CC0-1.0`), `project.responsible_maintainers`,
   `classification.arxiv` (1–8 codes), `classification.msc2020` (≤ 8), `automation.methods`,
   `review.status`, and a nonempty `sources`.  Authors and responsible maintainers are
   **reserved for humans** — AI contributions are credited in `automation.methods` and the
   narrative, never in either name field.  Origin must be unambiguous: this work is *original*,
   so at least one source has type `original-proof` with relationship `other` and every other
   relationship is `background` or `other`.

`enable_nanoda` is accepted but ignored — Palomar always runs both Lean's kernel and NanoDa.  The
lakefile side already complies: `lakefile.lean` with a committed `lake-manifest.json`, every
dependency a credential-free `https://github.com/owner/repo` pinned to a full 40-character SHA,
no submodules, no LFS.

## Negative controls

Both checks were confirmed to bite, and both should be re-run after any change here:

* adding `BB61.floor_of_quadratic_unit` to `std3.json` is rejected with
  `Illegal axiom detected: 'LY.entropyRate_floor'`;
* weakening one challenge hypothesis (`slope_neg_iff`'s `0 < R` to `0 ≤ R`) is rejected with
  `Challenge and solution theorem statement do not match: 'BB61.slope_neg_iff'`.
