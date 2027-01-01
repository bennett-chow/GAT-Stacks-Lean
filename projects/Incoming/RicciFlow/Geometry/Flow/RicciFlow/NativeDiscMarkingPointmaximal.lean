/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtargetform
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointdualgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingFullgap
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingHeatmove
import RicciFlow.Geometry.Flow.RicciFlow.NativeScalarPaths
import RicciFlow.Geometry.Flow.RicciFlow.NativeProperLipschitz
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointmetric
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRestore
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointlimit
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscResolutionCover
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointgaporder
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscCompactTwist
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockJets
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointtransport
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcompatible
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointcurveforms
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointfull
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointreach
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSourceInverse

/-! # The maximal smooth terminal open and its comparison locus -/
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

open FCapacityReferenceVolumeRicciProof

open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.ConvexLogCutoff

open GromovHausdorff
open scoped ENNReal

/-- The smaller open deletes just the additional centers missed by the
resolution. Record the exact algebraic condition on the smooth carrier. -/
def nativeDiscPointIntersection {M X N : Scheme.{0}} (p : M ⟶ X) (f : X ⟶ N)
    {V : Type*} (z : V → X) (Z : Set V) : Prop :=
  ∀ y, y ∈ Z ↔ (∃ D : X.Opens, z y ∈ D ∧ IsIso (p ∣_ D)) ∧
    ∃ O : N.Opens, f (z y) ∈ O ∧ IsIso (f ∣_ O)

/-- Identify the image of the comparison parameterization, keeping both
scheme isomorphism conditions separate. -/
def nativeDiscMarkingPointmaximalContract : Prop :=
  ∀ {M X N : Scheme.{0}} (p : M ⟶ X) (f : X ⟶ N)
    {U V : Type*} (m : U → M) (z : V → X) (i : U → V) (W : Set U) (Z : Set V),
    (∀ x, z (i x) = p (m x)) →
    (∀ y, y ∈ Set.range i ↔ ∃ D : X.Opens, z y ∈ D ∧ IsIso (p ∣_ D)) →
    (∀ x, x ∈ W ↔ ∃ O : N.Opens, f (p (m x)) ∈ O ∧ IsIso (f ∣_ O)) →
    ∀ e : W → Z, Function.Surjective e → (∀ x, (e x).val = i x.val) →
      nativeDiscPointIntersection p f z Z

/-- Surjectivity onto the smaller open and the lift equation determine
its exact algebraic complement inside the smooth source. -/
theorem native_disc_marking_pointmaximal : nativeDiscMarkingPointmaximalContract := by
  intro M X N p f U V m z i W Z hi hr hw e hs he y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := hs ⟨y, hy⟩
    have hid : i x.val = y := (he x).symm.trans (congrArg Subtype.val hx)
    refine ⟨(hr y).mp ⟨x.val, hid⟩, ?_⟩
    rw [← hid, hi]
    exact (hw x.val).mp x.property
  · rintro ⟨hy, ho⟩
    obtain ⟨x, rfl⟩ := (hr y).mpr hy
    rw [hi] at ho
    let a : W := ⟨x, (hw x).mpr ho⟩
    exact (he a) ▸ (e a).property

end DifferentialGeometry.PDE.RicciFlow
end
