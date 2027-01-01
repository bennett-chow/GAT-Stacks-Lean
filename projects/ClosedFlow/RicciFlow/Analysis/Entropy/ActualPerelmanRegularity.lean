/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedEntropyDerivative
import RicciFlow.Analysis.Entropy.ClosedPairingContinuity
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

/-- Joint smoothness of the actual Perelman density on any positive
part of the closed reversed slab, including its oldest face. -/
theorem actual_perelman_density_contMDiffOn
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hflow : IsRicciFlowOn g (Icc a b)) {A : Set ℝ} (hA : A ⊆ Ioc 0 (b - a))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (A ×ˢ univ))
    (hpos : ∀ r ∈ A, ∀ x, 0 < u r x) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × M => slicePerelmanV (g (b - q.1)) (u q.1) q.1 q.2) (A ×ˢ univ) := by
  have hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn (fun r => g (b - r)) A :=
    (reversed_ricci_flow_locally_smooth g hflow).mono
      (fun r hr => Ioc_subset_Icc_self (hA hr))
  exact contMDiffOn_slicePerelmanV_of_time_parameter
    (g := fun r => g (b - r)) (J := A) (u := u) (τ := id) hg.contMDiffOn hu hpos
    contDiffOn_id (fun r hr => (hA hr).1)

end RicciFlow.Analysis.Entropy
