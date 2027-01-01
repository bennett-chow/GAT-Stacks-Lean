/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness

/-! # The actual original metric coefficients on an observation box -/
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Analysis.Schauder
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {a b : ℝ}

/-- Principal coefficients of the actual original metric in the later core chart. -/
def laterPrincipal (B : KernelObservationBox I M a b) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  Matrix.of (fun i j => parabolicChartPrincipalCoefficient
    (fun r => (g r).restrictOpen B.source) B.laterChart i j (parabolicPoint t x))

/-- Drift of the actual original metric in the later core chart. -/
def laterDrift (B : KernelObservationBox I M a b) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ∑ i, parabolicChartDriftCoefficient (fun r => (g r).restrictOpen B.source)
    B.laterChart i (parabolicPoint t x) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i

/-- Principal coefficients of the original reflected metric in the earlier chart. -/
def earlierPrincipal (B : KernelObservationBox I M a b) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  Matrix.of (fun i j => parabolicChartPrincipalCoefficient
    (fun r => (g (-r)).restrictOpen B.source) B.earlierChart i j (parabolicPoint t x))

/-- Drift of the original reflected metric in the earlier core chart. -/
def earlierDrift (B : KernelObservationBox I M a b) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  ∑ i, parabolicChartDriftCoefficient (fun r => (g (-r)).restrictOpen B.source)
    B.earlierChart i (parabolicPoint t x) • EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i

/-- The actual original volume rate is the right-hand coefficient of the
reflected earlier-variable parabolic equation. -/
def earlierPotential (B : KernelObservationBox I M a b) (g : ℝ → SmoothRiemannianMetric I M)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
  parabolicChartPotentialCoefficient (I := I)
    (fun r (y : B.source) => volumeRateWithin g a b (-r) y.val)
    B.earlierChart (parabolicPoint t x)

end RicciFlow.Analysis.Heat.Evolving.KernelObservationBox
