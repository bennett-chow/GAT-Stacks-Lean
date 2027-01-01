import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The original scalar Euler polynomial used by the curvature-coordinate identities. -/
namespace IndexTheory
noncomputable section

/-- The Euler polynomial in full tensor squared norms and scalar curvature. -/
def eulerPolynomial4 (rmSq ricSq scalar : ℝ) : ℝ :=
  rmSq - 4 * ricSq + scalar ^ 2

end
end IndexTheory
