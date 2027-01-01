/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFibers

/-! # Complex points of the composite morphism -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.VectorField
open scoped InnerProductSpace ENNReal
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev

open CategoryTheory AlgebraicGeometry

/-- Complex points of the composite cover the target. The two
nonempty isomorphism opens need not be chosen compatibly. -/
def nativeDiscMarkingPointsContract : Prop :=
  ∀ {M Z X : Scheme.{0}} [IsIntegral M] [IsIntegral Z] [IsIntegral X]
    (r : M ⟶ Z) (u : Z ⟶ X) (U : Z.Opens) (V : X.Opens),
    Nonempty U → IsIso (r ∣_ U) → Nonempty V → IsIso (u ∣_ V) →
    ∀ {Y : Type*} (m : Y → M),
    let p := r ≫ u
    ∀ (s : X ⟶ Spec (CommRingCat.of ℂ)) [IsSeparated s] [LocallyOfFiniteType s]
      [IsProper (p ≫ s)] {N : Type*}
      (A₀ : Y ≃ {f : Spec (CommRingCat.of ℂ) ⟶ M // f ≫ p ≫ s = 𝟙 _})
      (B₀ : N ≃ {f : Spec (CommRingCat.of ℂ) ⟶ X // f ≫ s = 𝟙 _}),
      (∀ y, m y = (A₀ y).val (IsLocalRing.closedPoint ℂ)) →
      let q := fun y => B₀.symm ⟨(A₀ y).val ≫ p, by rw [Category.assoc, (A₀ y).property]⟩
      Function.Surjective q ∧ ∀ x y, q x = q y ↔ p (m x) = p (m y)

open private generic_transport from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscGraphField

/-- The closed image contains the generic point. In the inverse
image of each closed point choose a closed point of the source. -/
theorem native_disc_marking_points : nativeDiscMarkingPointsContract := by
  intro M Z X _ _ _ r u U V hU hr hV hu Y m p s _ _ _ N A₀ B₀ hm q
  have : UniversallyClosed p := UniversallyClosed.of_comp_of_isSeparated p s
  have hg : p (genericPoint M) = genericPoint X := by
    exact (congrArg u (generic_transport r U).1).trans (generic_transport u V).1
  have hs : Function.Surjective p := fun x =>
    (genericPoint_specializes x).mem_closed p.isClosedMap.isClosed_range ⟨_, hg⟩
  let A' := A₀.trans (pointEquivClosedPoint (p ≫ s))
  let B' := B₀.trans (pointEquivClosedPoint s)
  have hq (y : Y) : (B' (q y)).val = p (m y) := by
    change (B₀ (q y)).val (IsLocalRing.closedPoint ℂ) = _
    unfold q
    rw [B₀.apply_symm_apply, hm]
    rfl
  have he (x y : N) : x = y ↔ (B' x).val = (B' y).val :=
    ⟨by rintro rfl; rfl, fun h => B'.injective (Subtype.ext h)⟩
  refine ⟨?_, fun x y => by rw [he, hq, hq]⟩
  intro z
  have : JacobsonSpace M := LocallyOfFiniteType.jacobsonSpace (p ≫ s)
  have hcl : IsClosed (p ⁻¹' {(B' z).val}) := (B' z).property.preimage p.continuous
  obtain ⟨t, ht⟩ := hs (B' z).val
  obtain ⟨x, hx, hx'⟩ := nonempty_inter_closedPoints ⟨t, ht⟩ hcl.isLocallyClosed
  obtain ⟨y, hy⟩ := A'.surjective ⟨x, hx'⟩
  have hym : m y = x := (hm y).trans (congrArg Subtype.val hy)
  refine ⟨y, (he _ _).mpr ?_⟩
  rw [hq, hym]
  exact hx

end DifferentialGeometry.PDE.RicciFlow
end
