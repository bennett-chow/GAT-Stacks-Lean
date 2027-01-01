/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingPointuniformtrace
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

/-! # Intrinsic terminal rows from any dense family of marked tests -/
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

/-- The whole source has the same uniform trace. Any testing set with
dense marked image determines the physical and completed rows. -/
def nativeDiscPointAllRows {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V]
    {N : Type*} [TopologicalSpace N] (μ : Measure V) (p : V → N)
    (T : ℝ) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ) : Prop :=
  nativeDiscPointUniformTrace μ p T P k ∧
    ∀ D : Set V, DenseRange (fun x : D => p x.val) →
      nativeDiscRowTrace μ (fun x : D => p x.val) Subtype.val T P k ∧
      (∀ r, nativeDiscRowTrace μ (fun x : D => p x.val) Subtype.val T P r → r = k) ∧
      nativeDiscPointProbability μ (fun x : D => p x.val) Subtype.val T P k

/-- Allow a testing set to meet the restored centers or to omit them.
No knowledge of a density at boundary points is used for uniqueness. -/
def nativeDiscMarkingPointallrowsContract : Prop :=
  ∀ {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [BorelSpace V]
    {N : Type*} [TopologicalSpace N]
    (μ : Measure V) (p : V → N) (T : ℝ) (P : ℝ → (V →ᵇ ℝ) → V →ᵇ ℝ) (k : N → Lp ℝ 2 μ),
    nativeDiscPointUniformTrace μ p T P k → nativeDiscPointAllRows μ p T P k

open private trace_unique from RicciFlow.Geometry.Flow.RicciFlow.NativeDiscMarkingRowglue

/-- First restrict the full trace. Uniqueness at the density level uses
all bounded continuous tests, while completion needs only unit tests. -/
theorem native_disc_marking_pointallrows : nativeDiscMarkingPointallrowsContract := by
  intro V _ _ _ N _ μ p T P k hk
  refine ⟨hk, ?_⟩
  intro D hd
  let q := fun x : D => p x.val
  have h : nativeDiscRowTrace μ q Subtype.val T P k :=
    ⟨hk.1.1, fun f => ⟨(hk.1.2 f).1, fun x => (hk.2 f).tendsto_at x.val⟩⟩
  exact ⟨h, fun r hr => trace_unique μ q Subtype.val T P hd r k hr h,
    native_disc_marking_pointprobability μ q Subtype.val T P k hd h⟩

end DifferentialGeometry.PDE.RicciFlow
end
