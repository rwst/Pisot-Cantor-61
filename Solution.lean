/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import BB61.Saturation
import BB61.Floor
import BB61.PressureCriterion
import BB61.EntropyBudget
import BB61.RouteADepth
import BB61.Covering
import BB61.Criterion
import BB61.RouteANormalForm
import BB61.RouteAFamily
import BB61.RouteA
import BB61.GapSqrtThree
import ForMathlib.Dynamics.TopologicalPressure

/-!
# The development, re-exported for `comparator`

`comparator` compares the constants named in `comparator/*.json` between this module's
environment and `Challenge.lean`'s.  Twelve imports cover the nineteen certified statements of
Theorems A–D; nothing is proved here, and the development never imports this module.

| paper | module |
| --- | --- |
| A(i), A(ii) | `BB61/Saturation.lean` |
| A(iii) | `ForMathlib/Dynamics/TopologicalPressure.lean` |
| B(i), D at `2+√3` (pressure) | `BB61/Floor.lean` |
| B(ii) | `BB61/PressureCriterion.lean` |
| B(iv) | `BB61/EntropyBudget.lean` |
| C(i) | `BB61/RouteADepth.lean`, `BB61/Covering.lean`, `BB61/Criterion.lean` |
| C(ii) | `BB61/RouteANormalForm.lean` |
| C(iii) | `BB61/RouteAFamily.lean` |
| D at `2+√5` | `BB61/RouteA.lean` |
| D at `2+√3` (gap) | `BB61/GapSqrtThree.lean` |
-/
