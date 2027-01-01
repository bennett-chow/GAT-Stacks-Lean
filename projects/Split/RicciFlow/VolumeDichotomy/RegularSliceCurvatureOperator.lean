/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.FlatLineCurvatureCone
import RicciFlow.VolumeDichotomy.TangentGoodSlice
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalCross

/-! Curvature sign on every actual regular chart gives curvature sign on the
canonical global good-slice metric. The proof uses the genuine slice maps,
their invertible differentials, and naturality of the full Riemann tensor. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory TopologicalSpace DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open Bamler Bamler.MetricFlow
open scoped Bundle Manifold ContDiff Topology ENNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The canonical regular-slice metric inherits the full curvature
operator inequality, evaluated on all bivectors. -/
theorem sliceMetric_cone_of_regular_charts
    {I : Set ℝ} (F : MetricFlow.{u} I) (hI : I.OrdConnected) (hIn : I.Nontrivial)
    (t : ℝ) (n : ℕ) (hc : ∀ (φ : F.RegularChart), t ∈ φ.openTimes → ∀ x,
      metricAlgebraicCurvatureTensorAt (φ.metric t) x ∈ algebraicCurvatureOperatorNonnegativeCone) :
    ∀ x : SliceManifold F t n, metricAlgebraicCurvatureTensorAt (SliceManifold.metric F t n) x ∈
      algebraicCurvatureOperatorNonnegativeCone := by
  let : SigmaCompactSpace (SliceManifold F t n) := SliceManifold.sigmaCompactSpace hI hIn
  intro x
  obtain ⟨φ,⟨ht,hn⟩,a,rfl⟩ := x.exists_eq_toSliceManifold
  apply curvatureOperator_nonneg_of_localPull _ _ (φ.isLocalDiffeomorph_toSliceManifold ht hn) a
  rw [φ.localPullMetric_sliceMetric ht hn]
  exact hc φ ht a

end RicciFlow.VolumeDichotomy
