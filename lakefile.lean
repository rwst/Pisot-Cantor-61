/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Lake
open Lake DSL

package "lean-code" where
  version := v!"0.1.0"
  leanOptions := #[
    ⟨`pp.unicode.fun, true⟩,
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩
  ]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4"

/-- `leanprover/comparator`, pinned to a tag; it builds against this project's toolchain.
Provides the `comparator` executable and, transitively, `lean4export`; both are built by
`lake build comparator lean4export` and used by the `test` driver below. -/
require comparator from git
  "https://github.com/leanprover/comparator" @ "v4.34.0-rc2"


/-- The development.  The default `lake build` target: `Challenge` is deliberately not one,
being ten `sorry`s by design, and comparator builds it and `Solution` itself. -/
@[default_target]
lean_lib BB61 where
  globs := #[.submodules `BB61]

lean_lib ForMathlib where
  globs := #[.submodules `ForMathlib]

lean_lib CITED where
  globs := #[.submodules `CITED]

lean_lib Bugeaud where
  globs := #[.submodules `Bugeaud]

lean_lib BertinPisot where
  globs := #[.submodules `BertinPisot]

lean_lib BirkhoffErgodicThm where
  globs := #[.submodules `BirkhoffErgodicThm]



/-- The trusted statement of record: the certified theorems stated against Mathlib alone,
with `sorry` proofs.  Consumed by `comparator`, never imported by the development.

`Challenge.lean` states the formalized clauses of Theorems A–D of `paper.pdf`; the definitions
those statements mention are repeated verbatim under `Challenge/`, **one module per module of
the development that owns one**, because comparator compares definitions by value and the
auxiliary constants Lean lifts out of a definition (instance arguments, `Nat.AtLeastTwo`
witnesses) are named after their owner and shared per module. -/
lean_lib Challenge where
  globs := #[.andSubmodules `Challenge]

/-- The same statements as `Challenge`, in one module whose transitive import closure is Mathlib
and Lean core only — the shape the Palomar registry requires of a Challenge.  Generated from the
`Challenge/` tree by `scripts/flatten-challenge.py`; do not edit by hand.  It certifies exactly
what the per-module tree certifies (`comparator/*-flat.json`). -/
lean_lib ChallengeFlat where

/-- The development, re-exported for `comparator` to compare against `Challenge`.  Twelve
imports — the modules that own the nineteen certified statements — suffice; all of them are
sorry-free and std3 apart from the single cited axiom of the `cited-ly` lane. -/
lean_lib Solution where

/-! ## `lake test`: certify the challenge/solution pair with `leanprover/comparator`

`lake test` runs comparator on `comparator.json`, checking that the solution module proves the
exact statements of `Challenge`, within the axioms that file permits, and that the resulting
environment is re-accepted by the Lean kernel.

Comparator needs three binaries.  `lake build comparator lean4export` produces two of
them; `landrun` must be installed once by hand (Go, Linux/Landlock only).  Each is
overridable via `COMPARATOR_BIN`, `COMPARATOR_LEAN4EXPORT`, `COMPARATOR_LANDRUN`.
See `COMPARATOR.md`.
-/

/-- The comparator configs run by `lake test`, unless overridden by `lake test -- <cfg>…`.

Two axis: **axiom lane** × **challenge shape**.

One file per **axiom lane**: `std3*` certifies the seventeen statements that use nothing but
Lean's three standard axioms, and `cited-ly*` the two that additionally consume the cited
Ledrappier–Young floor `LY.entropyRate_floor`.  Splitting them is the point: the std3 lane's
guarantee would be weakened if the cited axiom were permitted throughout.

Two **challenge shapes** state the same theorems.  `Challenge` is the editable source: one
module per module of the development that owns a compared declaration.  `ChallengeFlat` is
generated from it by `scripts/flatten-challenge.py` and is a single module importing only
Mathlib — the shape the Palomar registry requires, its Challenge closure being restricted to
Lean core and Mathlib.  Both must pass: the flat file is what a submission uses, and the
per-module tree is what a human edits.  Only the `std3*` lanes are submittable to Palomar,
which admits no permitted axiom beyond the standard three. -/
def comparatorConfigs : Array String :=
  #["comparator/std3.json", "comparator/cited-ly.json",
    "comparator/std3-flat.json", "comparator/cited-ly-flat.json"]

/-- Resolve a binary: `$envVar` if set, else the first candidate path that exists, else
whatever `PATH` yields.  `none` if it cannot be found at all. -/
def findBinary (envVar name : String) (candidates : Array System.FilePath) :
    IO (Option String) := do
  if let some path ← IO.getEnv envVar then
    return some path
  for candidate in candidates do
    if ← candidate.pathExists then
      return some (← IO.FS.realPath candidate).toString
  let out ← IO.Process.output { cmd := "sh", args := #["-c", s!"command -v {name}"] }
  let path := out.stdout.trimAscii.toString
  return if out.exitCode == 0 && !path.isEmpty then some path else none

@[test_driver]
script test (args) do
  let ws ← getWorkspace
  let root := ws.dir
  let packages := root / ".lake" / "packages"

  let comparator? ← findBinary "COMPARATOR_BIN" "comparator"
    #[packages / "comparator" / ".lake" / "build" / "bin" / "comparator"]
  let lean4export? ← findBinary "COMPARATOR_LEAN4EXPORT" "lean4export"
    #[packages / "lean4export" / ".lake" / "build" / "bin" / "lean4export"]
  let landrun? ← findBinary "COMPARATOR_LANDRUN" "landrun" #[]

  let some comparator := comparator?
    | IO.eprintln "lake test: `comparator` not found. Run `lake build comparator lean4export`."
      return 1
  let some lean4export := lean4export?
    | IO.eprintln "lake test: `lean4export` not found. Run `lake build comparator lean4export`."
      return 1
  let some landrun := landrun?
    | IO.eprintln "lake test: `landrun` not found; comparator sandboxes every build with it."
      IO.eprintln "Install it once (Linux only — it uses Landlock):"
      IO.eprintln "  git clone https://github.com/Zouuup/landrun && cd landrun"
      IO.eprintln "  go build -o ~/.local/bin/landrun cmd/landrun/main.go"
      IO.eprintln "Then re-run, or point COMPARATOR_LANDRUN at the binary."
      return 1

  -- Reproduce `lake env` for the child: comparator shells out to `lake`, `lean` and
  -- `lean4export`, all of which need LEAN_PATH and the toolchain on PATH.
  let env := ws.augmentedEnvVars ++ #[
    ("COMPARATOR_LEAN4EXPORT", some lean4export),
    ("COMPARATOR_LANDRUN", some landrun)]

  let configs := if args.isEmpty then comparatorConfigs else args.toArray
  for config in configs do
    IO.println s!"\n=== comparator {config} ==="
    let child ← IO.Process.spawn { cmd := comparator, args := #[config], env, cwd := root }
    let rc ← child.wait
    if rc != 0 then
      IO.eprintln s!"lake test: comparator rejected {config}"
      return rc
  return 0
