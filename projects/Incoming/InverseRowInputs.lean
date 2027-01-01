/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing distance proof.
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphImmersion
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscStalkRatios
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSchemeGraph
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurve
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgrading
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingSpan

/-! # The projective inverse row on every affine prime -/

noncomputable section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization
open DifferentialGeometry.PDE.RicciFlow

namespace MMPCheck.Projective

attribute [local instance] MvPolynomial.gradedAlgebra
local notation "gradeℂ" => (fun n : ℕ => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)
local notation "baseℂ" => (fun n : ℕ =>
  Proj.toSpecZero (gradeℂ n) ≫ Spec.map (CommRingCat.ofHom (nativeDiscPointConstants n)))
local notation "Sℂ" => Spec (CommRingCat.of ℂ)

variable {M X : Scheme.{0}}


/-- Coordinates on the model generate the chart algebra over each
affine base open. Empty intersections are allowed. -/
def GraphCharts (p : M ⟶ X) {ι : Type*} (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)) : Prop :=
  nativeDiscCoordinateCover V z ∧
  ∀ (U : X.Opens), IsAffineOpen U → ∀ k,
    let Y := V k ⊓ p ⁻¹ᵁ U
    IsAffineOpen Y ∧
    letI := (p.appLE U Y inf_le_right).hom.toAlgebra
    let r := M.presheaf.map (homOfLE (show Y ≤ V k from inf_le_left)).op
    Algebra.adjoin Γ(X, U) (Set.range fun j => r (z k j)) = ⊤

/-- One field identification transports all the chart entries. -/
def ChartRow [IsIntegral M] [IsIntegral X] (p : M ⟶ X) {ι : Type*}
    (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)) (x : ι → X.functionField) : Prop :=
  (∃ i, x i = 1) ∧ (∀ i, x i ≠ 0 ↔ Nonempty (V i)) ∧
  ∃ F : M.functionField ≃+* X.functionField,
    (∀ (U : X.Opens) [Nonempty U] (Y : M.Opens) [Nonempty Y] (e : Y ≤ p ⁻¹ᵁ U)
      (a : Γ(X, U)), F (M.germToFunctionField Y (p.appLE U Y e a)) =
        X.germToFunctionField U a) ∧
    ∀ i [Nonempty (V i)] j, F (M.germToFunctionField (V i) (z i j)) = x j / x i

/-- Each affine prime sees the full inverse image of its neighborhood.
The isomorphism is for the prescribed morphism restricted on the base. -/
def ChartInverse [IsIntegral M] [IsIntegral X] (p : M ⟶ X) {ι : Type*} [Finite ι]
    (V : ι → M.Opens) (z : ∀ i, ι → Γ(M, V i)) (x : ι → X.functionField) : Prop :=
  GraphCharts p V z → ChartRow p V z x → nativeDiscPointCurveRow p x

/-- The requested inverse row uses all scheme primes. The resolution
embedding can have redundant or identically zero coordinates. -/
def ProjectiveInverseRow [IsIntegral M] [IsIntegral X] (p : M ⟶ X)
    (s : X ⟶ Sℂ) (n : ℕ) (j : M ⟶ Proj (gradeℂ n)) : Prop :=
  IsClosedImmersion j → IsSeparated s → j ≫ baseℂ n = p ≫ s →
  (∃ W : X.Opens, Nonempty W ∧ IsIso (p ∣_ W)) →
  ∃ x : Fin (n + 1) → X.functionField, nativeDiscPointCurveRow p x

end MMPCheck.Projective
end
