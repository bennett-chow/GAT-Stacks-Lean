/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.SlicePerelmanV
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Basic

/-! # Actual weighted backward Ricci-flow integrals -/
set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M

/-- Signed test mass of the actual density and weight in reversed volume. -/
def backwardMassPairing (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (u h : ℝ → M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, u τ x * h τ x ∂riemannianVolumeMeasure I M (g (T - τ))

/-- The canonical entropy against the actual weight and reversed volume. -/
def backwardEntropyPairing (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (u h : ℝ → M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, perelmanPotential (Module.finrank ℝ E) τ (u τ) x * u τ x * h τ x
    ∂riemannianVolumeMeasure I M (g (T - τ))

/-- The mixed Laplacian term with the exact sign used by the weighted identity. -/
def backwardLaplacianPairing (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (u h : ℝ → M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, u τ x * laplacian (LeviCivita (g (T - τ))) (g (T - τ)) (h τ) x
    ∂riemannianVolumeMeasure I M (g (T - τ))

/-- The actual Perelman density paired with the same weight and volume. -/
def backwardPerelmanPairing (g : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (u h : ℝ → M → ℝ) (τ : ℝ) : ℝ :=
  ∫ x, slicePerelmanV (g (T - τ)) (u τ) τ x * h τ x
    ∂riemannianVolumeMeasure I M (g (T - τ))

end RicciFlow.Analysis.Entropy
