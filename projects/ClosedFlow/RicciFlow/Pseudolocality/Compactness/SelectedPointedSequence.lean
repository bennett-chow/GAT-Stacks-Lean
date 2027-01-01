/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Contradiction.RescaledCylinder
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Defs
import DifferentialGeometry.Bundle.FiberBundleHausdorff

/-! # The canonical pointed sequence of actual curvature-normalized flows -/
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Pseudolocality.Contradiction
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

/-- The selected manifold and point with the exact shared rescaled terminal metric. -/
def SelectedCounterexample.rescaledPointed {n : ℕ} {a δ e α A : ℝ}
    {c : CompleteCounterexample.{u} n a δ e} (s : SelectedCounterexample c α A) :
    PointedRiemannianManifold.{u, 0, 0} 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) where
  M := c.M
  basepoint := s.point
  metric := rescaledMetricFamily c.g s.Q s.Q_pos s.time 0

/-- Completeness of the exact selected rescaled terminal metric. -/
theorem SelectedCounterexample.rescaledPointed_complete {n : ℕ} {a δ e α A : ℝ}
    {c : CompleteCounterexample.{u} n a δ e} (s : SelectedCounterexample c α A)
    (hα : 0 < α) : RiemannianMetricComplete s.rescaledPointed.metric :=
  (s.rescaled_cylinder hα).2.1 0 ⟨by linarith, le_rfl⟩

/-- Exact curvature one at the unchanged selected point of the rescaled terminal metric. -/
theorem SelectedCounterexample.rescaledPointed_curvature {n : ℕ} {a δ e α A : ℝ}
    {c : CompleteCounterexample.{u} n a δ e} (s : SelectedCounterexample c α A)
    (hα : 0 < α) : curvatureNorm s.rescaledPointed.metric s.rescaledPointed.basepoint = 1 :=
  (s.rescaled_cylinder hα).2.2.2.1

end RicciFlow.Pseudolocality.Contradiction
