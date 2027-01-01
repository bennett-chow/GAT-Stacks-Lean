/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Compactness.Construction
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs
import DifferentialGeometry.Geometry.Metric.Scaling
import DifferentialGeometry.Topology.Manifold.SmoothOrientation

/-!
# Geometric specifications for the two CFSZ targets

These are definitions of open theorem statements, not proofs of those statements.
The stronger time-zero blow-up formulation retains the actual closed Ricci flow,
curvature scales, smooth pointed convergence maps, and canonical convergence norms.
The original ancient-singularity-model formulation has a time-zero adapter in the blueprint.
-/

noncomputable section

open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology.Manifold Filter
open scoped Manifold ContDiff Topology

namespace RicciFlow.CFSZ

universe u

/-- The fixed real four-dimensional model; all distances below come from the metric. -/
abbrev ModelSpace := EuclideanSpace ℝ (Fin 4)

abbrev Model := 𝓘(ℝ, ModelSpace)

abbrev PointedFourManifold := PointedRiemannianManifold Model

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Full tensor curvature norm, using the upstream covariant-tensor contraction. -/
def fullCurvature (L : PointedFourManifold) (x : L.M) : ℝ :=
  curvDerivNorm 0 L.metric x

/-- Riemannian distance; connectedness ensures this finite distance is faithful. -/
def metricDistance (L : PointedFourManifold) (x y : L.M) : ℝ :=
  (riemannianEDistOf L.metric x y).toReal

/-- A bounded-curvature conclusion with its bound quantified explicitly. -/
def HasBoundedFullCurvature (L : PointedFourManifold) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : L.M, fullCurvature L x ≤ C

/-- Quadratic growth about one specified basepoint. -/
def HasQuadraticFullCurvatureAt (L : PointedFourManifold) (o : L.M) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : L.M,
    fullCurvature L x ≤ C * (metricDistance L x o + 1) ^ 2

/-- Time-zero slices of the actual parabolic rescalings of an actual closed flow. -/
def rescaledSliceSequence (N : PointedFourManifold) {T : ℝ} {hT : 0 < T}
    (S : SolutionOn (I := Model) (M := N.M) (RealTimeInterval.closedOpen 0 T hT))
    (t : ℕ → ℝ) (p : ℕ → N.M) (Q : ℕ → ℝ) (hQ : ∀ i, 0 < Q i) :
    PointedRiemannianSeq Model where
  obj i := { N with basepoint := p i, metric := scaleMetric (Q i) (hQ i) (S.family.metric (t i)) }

/-- A genuine geometric blow-up witness. No ALE, noncollapse, or growth conclusion is a field. -/
structure FiniteTimeBlowupSlice (L : PointedFourManifold) where
  ambient : PointedFourManifold
  compact : CompactSpace ambient.M
  connected : ConnectedSpace ambient.M
  orientation : SmoothOrientation Model ambient.M
  finalTime : ℝ
  finalTime_pos : 0 < finalTime
  flow : SolutionOn (I := Model) (M := ambient.M)
    (RealTimeInterval.closedOpen 0 finalTime finalTime_pos)
  isFlow : IsSolutionOn flow
  times : ℕ → ℝ
  times_mem : ∀ i, times i ∈ Set.Ico 0 finalTime
  times_tendsto : Tendsto times atTop (𝓝 finalTime)
  points : ℕ → ambient.M
  scales : ℕ → ℝ
  scales_pos : ∀ i, 0 < scales i
  scales_curvature : ∀ i,
    scales i = curvDerivNorm 0 (flow.family.metric (times i)) (points i)
  scales_tendsto : Tendsto scales atTop atTop
  maps : PointedRiemannianConvergenceMaps
    (rescaledSliceSequence ambient flow times points scales scales_pos) L id
  convergence : MetricConvergenceData maps
  canonical_domains : ∀ k,
    convergence.domain k = CanonicalMetricCompactness.canonicalSourceData maps k
  complete : MetricComplete L
  limit_connected : ConnectedSpace L.M

/-- Open stronger steady target. Its proof would imply CFSZ Theorem 1 via the slice adapter. -/
def SteadyTarget : Prop :=
  ∀ L : PointedFourManifold.{u}, Nonempty (FiniteTimeBlowupSlice L) →
    ∀ f : C^∞⟮Model, L.M; ℝ⟯,
      gradientRicciSoliton L.metric f 0 → HasBoundedFullCurvature L

/-- Open stronger shrinking target, for every positive soliton parameter.
The constant may depend on the soliton and basepoint. This formulation avoids rescaling
a curvature-normalized blow-up witness merely to normalize the soliton parameter. -/
def ShrinkingTarget : Prop :=
  ∀ L : PointedFourManifold.{u}, Nonempty (FiniteTimeBlowupSlice L) →
    ∀ f : C^∞⟮Model, L.M; ℝ⟯, ∀ sigma : ℝ, 0 < sigma →
      gradientRicciSoliton L.metric f sigma →
        ∀ o : L.M, HasQuadraticFullCurvatureAt L o

end RicciFlow.CFSZ
