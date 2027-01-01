/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointpositive
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Principal parameters on the original normal curve -/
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

open CategoryTheory AlgebraicGeometry

open DifferentialGeometry.Integral.Measure
attribute [local instance] ComplexManifold.realIsManifold

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Riemannian UniformSpace

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped BoundedContinuousFunction

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry
open DifferentialGeometry.ComplexDifferential.KahlerDirichletHessian

open DifferentialGeometry.Geometry.VectorField

open FCapacityCanonicalApproximation

open HomogeneousLocalization

/-- The scheme dimension bound and normality at every prime. -/
def nativeDiscPointNormalCurve (X : Scheme.{0}) : Prop :=
  Order.krullDim X ≤ 1 ∧ ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- On a locally Noetherian integral normal curve, every stalk is
a principal ideal ring, including the field case. The actual points
thus satisfy the single parameter criterion. -/
def nativeDiscMarkingPointnormalcurveContract : Prop :=
  ∀ (X : Scheme.{0}) [IsIntegral X] [IsLocallyNoetherian X],
    nativeDiscPointNormalCurve X →
      (∀ x : X, IsPrincipalIdealRing (X.presheaf.stalk x)) ∧
      ∀ {Y : Type*} (m : Y → X), nativeDiscPointDimension m 1

private lemma curve_local_pid (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] [Ring.KrullDimLE 1 R] :
    IsPrincipalIdealRing R := by
  have hd : Ring.DimensionLEOne R :=
    ⟨fun {_} => Ring.krullDimLE_one_iff_of_noZeroDivisors.mp ‹Ring.KrullDimLE 1 R› _⟩
  have : IsDedekindDomain R :=
    (isDedekindDomain_iff R (FractionRing R)).mpr
      ⟨inferInstance, inferInstance, hd, (isIntegrallyClosed_iff (FractionRing R)).mp
        inferInstance⟩
  infer_instance

/-- The coheight of each point is bounded by the dimension of the source.
Local Dedekind rings also handle the zero maximal ideal without choosing a
nonzero uniformizer at the generic point. -/
theorem native_disc_marking_pointnormalcurve : nativeDiscMarkingPointnormalcurveContract := by
  intro X _ _ hX
  have hp (x : X) : IsPrincipalIdealRing (X.presheaf.stalk x) := by
    have h : Order.coheight x ≤ (1 : ℕ) := by
      have hle := (Order.coheight_le_krullDim x).trans hX.1
      exact_mod_cast hle
    have := krullDimLE_of_coheight_le h
    have := hX.2 x
    exact curve_local_pid _
  refine ⟨hp, ?_⟩
  intro Y m y
  have := hp (m y)
  let I := IsLocalRing.maximalIdeal (X.presheaf.stalk (m y))
  obtain ⟨a, ha⟩ := (inferInstance : I.IsPrincipal).principal
  exact ⟨fun _ => a, by simpa only [Set.range_const] using ha⟩

end DifferentialGeometry.PDE.RicciFlow
end
