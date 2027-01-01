/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.LieGroup.OrderedCoordinates
import RicciFlow.Geometry.LieGroup.VectorExponential

/-! # Actual ordered exponential coordinates for the line and zero space

The line is the factor used in each codimension-one semidirect extension.
A zero-dimensional vector group supplies the initial induction case.
-/

noncomputable section
open scoped Manifold ContDiff
open LieGroup
namespace Multiplicative

/-- The real vector group has the single coordinate vector `1`, with the actual
one-parameter curve as its global coordinate diffeomorphism. -/
def orderedCoordinatesReal :
    OrderedExponentialCoordinates (I := 𝓘(ℝ, ℝ)) (G := Multiplicative ℝ) PUnit where
  vectors _ := (1 : ℝ)
  order := [PUnit.unit]
  diffeomorph := (ContinuousLinearEquiv.funUnique PUnit ℝ ℝ).toDiffeomorph
  apply_eq t := by
    change ofAdd (t PUnit.unit) = oneParameterCurve (I := 𝓘(ℝ, ℝ))
      (G := Multiplicative ℝ) (1 : ℝ) (t PUnit.unit) * (1 : Multiplicative ℝ)
    rw [mul_one, oneParameterCurve_eq]
    change t PUnit.unit = t PUnit.unit * 1
    exact (mul_one _).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [Subsingleton E]

/-- The zero-dimensional vector group has genuine global empty exponential coordinates. -/
def orderedCoordinatesOfSubsingleton :
    OrderedExponentialCoordinates (I := 𝓘(ℝ, E)) (G := Multiplicative E) PEmpty where
  vectors := PEmpty.elim
  order := []
  diffeomorph :=
    (LinearEquiv.ofSubsingleton (R := ℝ) (PEmpty → ℝ) E).toContinuousLinearEquiv.toDiffeomorph
  apply_eq _ := Subsingleton.elim _ _

end Multiplicative
