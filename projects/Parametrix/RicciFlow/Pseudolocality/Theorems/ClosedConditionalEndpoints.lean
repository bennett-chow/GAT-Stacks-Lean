/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Theorems.ClosedFromSharedProducers
import RicciFlow.Pseudolocality.Theorems.PureCurvature

/-! # Closed pseudolocality conditional on the unchanged shared producers -/
set_option autoImplicit false
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology
namespace RicciFlow.Pseudolocality
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Entropy RicciFlow.Geometry.Flow
open RicciFlow.Pseudolocality.Contradiction
universe u

variable {n : ℕ}
    (hkernel : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M],
      ∀ {D : RealTimeInterval} (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n)))
        (M := M) D) (b c : ℝ), closedRicciKernelForPseudolocalityStatement S b c)
    (hscale : ∀ (M : Type u) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
      [T2Space M] [CompactSpace M] [ConnectedSpace M],
      ∀ (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) M)
        (K : KernelFunction M) (b c scale : ℝ) (hscale : 0 < scale) (t₀ : ℝ),
        parabolicKernelRescalingStatement g K b c scale hscale t₀)

include hkernel hscale

/-- The exact full-radius closed P+ statement in every dimension at least two,
conditional on the unchanged reviewed shared Ricci kernel and rescaling producers.
The radius normalization and both constants are those of the original contract. -/
theorem closed_pseudolocality_plus_of_shared_producers (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) : ClosedPseudolocalityPlus.{u} n a := by
  cases n with
  | zero => omega
  | succ m =>
    apply closedPseudolocalityPlus_iff_normalized.mpr
    exact normalized_closed_pseudolocality_of_shared_producers (by omega) ha hkernel hscale

/-- The exact full-radius closed pure a/t statement follows from the same
shared producers. Its constants may differ, exactly as allowed by Revision 48. -/
theorem closed_pseudolocality_zero_of_shared_producers (hn : 2 ≤ n)
    {a : ℝ} (ha : 0 < a) : ClosedPseudolocalityZero.{u} n a := by
  apply closedPseudolocalityZero_of_plus ha
  exact closed_pseudolocality_plus_of_shared_producers hkernel hscale hn (by linarith)

end RicciFlow.Pseudolocality
