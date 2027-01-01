/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.CanonicalLimit
import DifferentialGeometry.Geometry.Flow.RicciFlow.Compactness.Fields.PointedPullbackExtensions

/-! # Automatic sigma compactness of actual comparison domains

These are the actual open source/target domains of the native partial
comparison diffeomorphisms, rather than additional model conditions.
-/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u v uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- Every source domain in an ordinary pointed comparison family is sigma
compact automatically; no connectedness or curvature hypothesis is needed. -/
theorem pointedCGHMaps_source_isSigmaCompact
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{v, uE, uH} (I := I)} {σ : ℕ → ℕ}
    (Φ : PointedCGHMaps X P σ) (k : ℕ) : IsSigmaCompact (Φ.source k) :=
  DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (Φ.source_open k)

/-- The target domains enjoy the same automatic open-domain property. -/
theorem pointedCGHMaps_target_isSigmaCompact
    {X : PointedFlowSeq.{u, uE, uH} (I := I)}
    {P : PointedRiemannianManifold.{v, uE, uH} (I := I)} {σ : ℕ → ℕ}
    (Φ : PointedCGHMaps X P σ) (k : ℕ) :
    letI : TopologicalSpace (X.term (σ k)).M := (X.term (σ k)).topology
    IsSigmaCompact (Φ.target k) := by
  let := (X.term (σ k)).topology
  let := (X.term (σ k)).charted
  let := (X.term (σ k)).smooth
  let := (X.term (σ k)).t2
  let := (X.term (σ k)).sigmaCompact
  exact DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (Φ.target_open k)

end RicciFlow.VolumeDichotomy
