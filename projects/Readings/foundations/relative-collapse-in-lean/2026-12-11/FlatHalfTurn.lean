/-
Ricci Flow Stacks Project. Euclidean half-turn and horizontal translation.
A small standalone companion using Mathlib at c55e6e786f49471c72fbddbec5415808896aec1e,
Lean 4.35.0-rc3. The motions preserve the standard Euclidean metric in these coordinates.
-/
import Mathlib.Algebra.Group.End
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option autoImplicit false
section HalfTurnExample
noncomputable section
namespace RicciFlow.Geometrization.SeifertSide
/-- Cartesian coordinates of the Euclidean half-turn example. -/
abbrev CartesianPoint := ℝ × ℝ × ℝ

/-- Rotate the horizontal plane by a half-turn and go up one unit. -/
def axialHalfTurn : Equiv.Perm CartesianPoint where
  toFun q := (-q.1,-q.2.1,q.2.2+1)
  invFun q := (-q.1,-q.2.1,q.2.2-1)
  left_inv := by rintro ⟨x,y,z⟩; simp
  right_inv := by rintro ⟨x,y,z⟩; simp

/-- Translate by one unit in the first horizontal direction. -/
def horizontalUnit : Equiv.Perm CartesianPoint where
  toFun q := (q.1+1,q.2)
  invFun q := (q.1-1,q.2)
  left_inv := by rintro ⟨x,y,z⟩; simp
  right_inv := by rintro ⟨x,y,z⟩; simp

/-- Noncommuting Euclidean motions can have commuting powers. The square of the screw
motion is exactly translation by two vertical units. -/
theorem half_turn_and_translation :
    (∀ q : CartesianPoint, (axialHalfTurn^2) q = (q.1,q.2.1,q.2.2+2)) ∧
      ¬ Commute axialHalfTurn horizontalUnit ∧ Commute (axialHalfTurn^2) horizontalUnit := by
  have twice (q : CartesianPoint) : (axialHalfTurn^2) q = (q.1,q.2.1,q.2.2+2) := by
    rcases q with ⟨x,y,z⟩
    change (- -x,- -y,(z+1)+1) = (x,y,z+2)
    simp [add_assoc]
    ring
  refine ⟨twice,?_,?_⟩
  · intro h
    have eq := congrArg (fun e : Equiv.Perm CartesianPoint => (e (0,0,0)).1) h.eq
    change -((0:ℝ)+1) = -0+1 at eq
    norm_num at eq
  · apply Equiv.ext
    intro q
    change (axialHalfTurn^2) (horizontalUnit q) = horizontalUnit ((axialHalfTurn^2) q)
    rw [twice,twice]
    rfl

#print axioms half_turn_and_translation
end RicciFlow.Geometrization.SeifertSide
end
end HalfTurnExample
