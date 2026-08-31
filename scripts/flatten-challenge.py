"""Generate `ChallengeFlat.lean` from the `Challenge/` tree.

The Palomar registry requires a Challenge whose transitive import closure is Lean core and
Mathlib only, so the per-module tree cannot be submitted as it stands.  This concatenates the
modules in dependency order, taking the union of their Mathlib imports and wrapping each former
module in an anonymous `section` so its `open`s and `variable`s stay scoped exactly as the module
boundary scoped them.  Declaration names are unaffected.

Two things must hold for the result to compare equal to the development, and both are arranged
elsewhere rather than here:

*   the import union fixes which `NormedSpace R R` instance the Bochner integral elaborates to,
    so `ForMathlib/Dynamics/TopologicalPressure.lean` imports `Analysis.InnerProductSpace.Basic`
    to make the same choice; and
*   every definition whose body mentions a real numeral `>= 2` lives in one module on both sides
    (`BB61/RouteAConstants.lean`), because Lean's auxiliary-proof cache is module-local.

Run from anywhere; rewrites `ChallengeFlat.lean` in place.
"""

import pathlib

ROOT = pathlib.Path("/home/ralf/math/paper-repos/Pisot-Cantor-61")

ORDER = [
    "Challenge/ForMathlib/ModOne.lean",
    "Challenge/ForMathlib/PisotNumber.lean",
    "Challenge/ForMathlib/KolmogorovSinai.lean",
    "Challenge/ForMathlib/TopologicalPressure.lean",
    "Challenge/ForMathlib/PathGrowth.lean",
    "Challenge/ForMathlib/PressureTransfer.lean",
    "Challenge/BB61/Defs.lean",
    "Challenge/BB61/RouteAConstants.lean",
    "Challenge/BB61/Invariant.lean",
    "Challenge/BB61/Factor.lean",
    "Challenge/BB61/Certificate.lean",
    "Challenge/BB61/Saturation.lean",
    "Challenge/BB61/PressureCriterion.lean",
    "Challenge/CITED/LedrappierYoung.lean",
    "Challenge/BB61/Floor.lean",
    "Challenge/BB61/Criterion.lean",
    "Challenge/BB61/EntropyBudget.lean",
    "Challenge/BB61/RouteANormalForm.lean",
    "Challenge/BB61/RouteADepth.lean",
    "Challenge/BB61/Covering.lean",
    "Challenge/BB61/RouteA.lean",
    "Challenge/BB61/GapSqrtThree.lean",
    "Challenge/BB61/RouteAFamily.lean",
]

HEADER = """/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
"""

imports = set()
bodies = []

for rel in ORDER:
    src = (ROOT / rel).read_text()
    lines = src.split("\n")
    # drop the 5-line CC0 header
    assert lines[0] == "/-" and lines[4] == "-/", rel
    lines = lines[5:]
    keep = []
    for ln in lines:
        if ln.startswith("import "):
            if not ln.startswith("import Challenge"):
                imports.add(ln)
            continue
        keep.append(ln)
    body = "\n".join(keep).strip("\n")
    bodies.append((rel, body))

out = [HEADER]
out.append("\n".join(sorted(imports)))
out.append("")
out.append("""/-!
# The statements of record: Theorems A-E of `paper.pdf`

Flat form: a single module whose transitive import closure is Mathlib and Lean core only, as
`palomar-registry.org` requires of a Challenge.  Each former `Challenge/*` module becomes an
anonymous `section`, which keeps its `open`s and `variable`s scoped exactly as the module
boundary did, without affecting any declaration name.
-/""")
out.append("")

for rel, body in bodies:
    out.append(f"section -- {rel}")
    out.append("")
    out.append(body)
    out.append("")
    out.append(f"end -- {rel}")
    out.append("")

text = "\n".join(out).rstrip("\n") + "\n"
(ROOT / "ChallengeFlat.lean").write_text(text)
n_lines = text.count("\n")
print(f"wrote ChallengeFlat.lean: {n_lines} lines, {len(text.encode())} bytes, {len(imports)} imports")
