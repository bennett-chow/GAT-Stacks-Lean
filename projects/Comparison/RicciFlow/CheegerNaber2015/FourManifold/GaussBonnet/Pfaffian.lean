/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic

/-! The curvature Pfaffian and the four-dimensional quadratic Euler polynomial in
an orthonormal frame. The wedge uses all six increasing (2,2)-shuffles. -/
noncomputable section
namespace DifferentialGeometry.FourManifold
local notation "Idx" => Fin 4
local notation "Curv" => Idx → Idx → Idx → Idx → ℝ

/-- Evaluation of the ordinary wedge of two alternating two-forms on the ordered
four-frame, in terms of their coefficients on this frame. -/
def wedgeTwoOnFourFrame (A B : Idx → Idx → ℝ) : ℝ :=
  A 0 1 * B 2 3 - A 0 2 * B 1 3 + A 0 3 * B 1 2 +
    A 1 2 * B 0 3 - A 1 3 * B 0 2 + A 2 3 * B 0 1

/-- The degree-four Pfaffian of the skew curvature matrix of two-forms in the
ordered frame. Interchanging the sign of all curvature forms preserves this value. -/
def curvaturePfaffianOnFrame (R : Curv) : ℝ :=
  wedgeTwoOnFourFrame (R 0 1) (R 2 3) - wedgeTwoOnFourFrame (R 0 2) (R 1 3) +
    wedgeTwoOnFourFrame (R 0 3) (R 1 2)

/-- Trace of the first and last slots, in the curvature convention
`R(X,Y,Z,W)=⟨Rm(X,Y)Z,W⟩`. -/
def ricciTraceOnFourFrame (R : Curv) (i j : Idx) : ℝ :=
  ∑ k : Idx, R k i j k

private def orderAlternatingPair (f : Idx → Idx → ℝ) (i j : Idx) : ℝ :=
  if i = j then 0 else if i < j then f i j else -f j i

private theorem orderAlternatingPair_eq (f : Idx → Idx → ℝ) (h : ∀ i j, f i j = -f j i)
    (i j : Idx) : orderAlternatingPair f i j = f i j := by
  by_cases hij : i = j
  · subst j; simp [orderAlternatingPair]; linarith [h i i]
  · by_cases hlt : i < j
    · simp only [orderAlternatingPair,ite_eq_right hij,ite_eq_left hlt]
    · simp only [orderAlternatingPair,ite_eq_right hij,ite_eq_right hlt]; exact (h i j).symm

private def orderCurvaturePairs (R : Curv) (i j k l : Idx) : ℝ :=
  if 4*i.val+j.val ≤ 4*k.val+l.val then R i j k l else R k l i j

/-- The Pfaffian of the curvature forms contracts to the complete Euler energy density.
Only the two skew symmetries and pair exchange enter this algebraic identity. -/
theorem eight_mul_curvaturePfaffianOnFrame (R : Curv)
    (h₁ : ∀ i j k l, R i j k l = -R j i k l)
    (h₂ : ∀ i j k l, R i j k l = -R i j l k)
    (h₃ : ∀ i j k l, R i j k l = R k l i j) :
    8 * curvaturePfaffianOnFrame R =
      (∑ i, ∑ j, ∑ k, ∑ l, (R i j k l)^2) -
      4*(∑ i, ∑ j, (ricciTraceOnFourFrame R i j)^2) +
      (∑ i, ricciTraceOnFourFrame R i i)^2 := by
  let F : Curv := fun i j k l => orderAlternatingPair (fun a b =>
    orderAlternatingPair (orderCurvaturePairs R a b) k l) i j
  have hp (a b c d : Idx) : orderCurvaturePairs R a b c d = R a b c d := by
    unfold orderCurvaturePairs; split <;> first | rfl | exact h₃ ..
  have hRF : R = F := by
    funext i j k l
    dsimp only [F]
    simp_rw [show ∀ a b, orderCurvaturePairs R a b = R a b from fun a b => funext₂ (hp a b)]
    simp_rw [orderAlternatingPair_eq _ (h₂ _ _)]
    exact (orderAlternatingPair_eq _ (fun a b => h₁ a b k l) _ _).symm
  rw [hRF]
  norm_num [F,curvaturePfaffianOnFrame,wedgeTwoOnFourFrame,ricciTraceOnFourFrame,Fin.sum_univ_four,
    orderAlternatingPair,orderCurvaturePairs]
  ring

end DifferentialGeometry.FourManifold
