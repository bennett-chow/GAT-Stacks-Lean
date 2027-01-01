/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Heat.Evolving.KernelWithinRegularity

/-! # Regularity of actual compact terminal-data adjoint evolution -/
noncomputable section
open Set Filter Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Actual evolution of compact terminal data in the earlier kernel variable,
with the original terminal slice volume and exact data at equal time. -/
def compactAdjointEvolution (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) (f : M → ℝ) (s : ℝ) (y : M) : ℝ :=
  if s = T then f y else ∫ x, K x T y s * f x ∂riemannianVolumeMeasure I M (g T)

/-- On a closed manifold this is the original adjoint evolution exactly. -/
theorem compactAdjointEvolution_eq_adjointEvolution [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (T : ℝ) (f : M → ℝ) :
    compactAdjointEvolution g K T f = adjointEvolution g K T f := rfl

end RicciFlow.Analysis.Heat.Evolving
