/-
(C) 2026 Ralf Stephan, in collaboration with Claude Code.
Released under CC0 1.0 Universal (public-domain dedication).
See https://creativecommons.org/publicdomain/zero/1.0/
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.ComputeDegree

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
