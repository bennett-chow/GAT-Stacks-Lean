/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedEntropyDerivative
import RicciFlow.Analysis.Entropy.PerelmanEvolution
import RicciFlow.Analysis.Entropy.SlicePerelmanRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelWeightedHeat
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Monotonicity for arbitrary positive conjugate densities -/
set_option autoImplicit false
noncomputable section
open Set Filter Bundle MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Geometry.Flow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Analysis.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual Ricci-flow Perelman source is nonpositive for any positive
conjugate solution; compactness and kernel representation are unnecessary. -/
theorem actual_conjugate_perelman_source_nonpos
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn g (Icc a b)) (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioo 0 (b - a) ×ˢ univ))
    (hpos : ∀ τ ∈ Ioo 0 (b - a), ∀ x, 0 < u τ x)
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    {τ : ℝ} (hτ : τ ∈ Ioo 0 (b - a)) (x : M) :
    let v := fun r => slicePerelmanV (g (b - r)) (u r) r
    deriv (fun r => v r x) τ - laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (v τ) x +
      metricScalarAt (g (b - τ)) x * v τ x ≤ 0 := by
  let S : SolutionOn (I := I) (M := M) (RealTimeInterval.closed a b hab.le) :=
    { base := { metric := g } }
  have hS : IsSolutionOn S := hflow.isSolutionOn (uniqueDiffOn_Icc hab)
  have hU := isHeatPotOn_of_conjugate_equation S hτ u hu hueq
  exact slicePerelmanV_backward_adjoint_nonpos S hS b u hU
    (fun r hr => hpos r hr.1) hτ hτ.1
    (show b - τ ∈ Ioo a b from ⟨by linarith [hτ.2], by linarith [hτ.1]⟩) x

end RicciFlow.Analysis.Entropy
