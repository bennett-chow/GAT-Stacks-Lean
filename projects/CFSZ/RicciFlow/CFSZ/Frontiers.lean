/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import RicciFlow.CFSZ.Specifications
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Invariance

/-!
# Open geometric targets with actual tensors and measures

Every declaration in this file is a proposition definition. None asserts its own proof.
These contracts expose what remains after the proved source-flow noncollapse theorem.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.CFSZ

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Vanishing of the actual Ricci tensor. -/
def IsRicciFlat (L : PointedFourManifold) : Prop :=
  ∀ x : L.M, ∀ v w : TangentSpace Model x, ricciTensor L.metric x v w = 0

/-- The actual Riemannian volume of the intrinsic open ball. -/
def ballVolume (L : PointedFourManifold) (p : L.M) (r : ℝ) : ℝ≥0∞ :=
  let : MeasurableSpace L.M := borel L.M
  riemannianVolumeMeasure Model L.M L.metric
    {x : L.M | riemannianEDistOf L.metric p x < ENNReal.ofReal r}

/-- Scalar-only, spatial noncollapse at every positive radius, with one constant. -/
def ScalarNoncollapsed (L : PointedFourManifold) (kappa : ℝ) : Prop :=
  0 < kappa ∧ ∀ p : L.M, ∀ r : ℝ, 0 < r →
    (∀ x : L.M, riemannianEDistOf L.metric p x < ENNReal.ofReal r →
      r ^ 2 * metricScalarAt L.metric x ≤ 1) →
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ 4 ≤ ballVolume L p r

/-- A single positive constant controls the growth of every ball about the basepoint. -/
def HasEuclideanVolumeGrowth (L : PointedFourManifold) : Prop :=
  ∃ kappa : ℝ, 0 < kappa ∧ ∀ r : ℝ, 0 < r →
    ENNReal.ofReal kappa * ENNReal.ofReal r ^ 4 ≤ ballVolume L L.basepoint r

/-- OPEN: inherit scalar noncollapse from the closed flow through its rescaled slices. -/
def SourceScalarInheritanceTarget : Prop :=
  ∀ L : PointedFourManifold.{0}, Nonempty (FiniteTimeBlowupSlice L) →
    ∃ kappa : ℝ, ScalarNoncollapsed L kappa

end RicciFlow.CFSZ
