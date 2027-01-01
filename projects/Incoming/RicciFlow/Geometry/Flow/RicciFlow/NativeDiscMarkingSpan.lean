/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingIdeal

/-! # Section generation on the joint affine chart -/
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

/-- Restriction of the two ambient affine charts to the common
open generates its section ring. The first map is a closed immersion. -/
def nativeDiscMarkingSpanContract : Prop :=
  ∀ {M P X S : Scheme.{0}} [IsAffine S] (i : M ⟶ P) [IsClosedImmersion i]
    (p : M ⟶ X) (f : X ⟶ S) [IsSeparated f] (V : P.Opens) (U : X.Opens),
    IsAffineOpen V → IsAffineOpen U →
    let W := i ⁻¹ᵁ V ⊓ p ⁻¹ᵁ U
    IsAffineOpen W ∧
      ∀ T : Subring Γ(M, W),
        (∀ x : Γ(P, V), i.appLE V W inf_le_left x ∈ T) →
        (∀ z : Γ(X, U), p.appLE U W inf_le_right z ∈ T) →
        ∀ w, w ∈ T

/-- First take the graph over the source preimage. Lift an
arbitrary source section through the closed immersion. -/
theorem native_disc_marking_span : nativeDiscMarkingSpanContract := by
  intro M P X S _ i _ p f _ V U hV hU W
  obtain ⟨hW, hs⟩ := native_disc_graph_span p f U (i ⁻¹ᵁ V) hU (hV.preimage i)
  refine ⟨hW, ?_⟩
  intro T hi hp
  refine hs T ?_ hp
  intro x
  obtain ⟨z, rfl⟩ := i.app_surjective V hV x
  exact hi z

end DifferentialGeometry.PDE.RicciFlow
end
