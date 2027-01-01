/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedEntropyDerivative
import RicciFlow.Analysis.Entropy.ActualPerelmanSource
import RicciFlow.Analysis.Entropy.ActualPerelmanRegularity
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
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual weighted Perelman integral is antitone for any positive
conjugate solution and any nonnegative backward heat weight. -/
theorem closed_perelman_pairing_antitoneOn
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ} (hab : a < b)
    (hflow : IsRicciFlowOn g (Icc a b)) (u h : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Ioc 0 (b - a) ×ˢ univ))
    (hh : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry h)
      (Ioc 0 (b - a) ×ˢ univ))
    (hpos : ∀ τ ∈ Ioc 0 (b - a), ∀ x, 0 < u τ x)
    (hueq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => u s x)
      (laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (u τ) x -
        metricScalarAt (g (b - τ)) x * u τ x) τ)
    (hheq : ∀ τ ∈ Ioo 0 (b - a), ∀ x, HasDerivAt (fun s => h s x)
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ)
    (hhpos : ∀ τ ∈ Ioc 0 (b - a), ∀ x, 0 ≤ h τ x) :
    AntitoneOn (backwardPerelmanPairing g b u h) (Ioc 0 (b - a)) := by
  have hsub : Ioo (0 : ℝ) (b - a) ×ˢ (univ : Set M) ⊆ Ioc 0 (b - a) ×ˢ univ :=
    Set.prod_mono Ioo_subset_Ioc_self Subset.rfl
  let v := fun r => slicePerelmanV (g (b - r)) (u r) r
  have hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry v)
      (Ioc 0 (b - a) ×ˢ univ) :=
    actual_perelman_density_contMDiffOn g hflow Subset.rfl u hu hpos
  have hc : ContinuousOn (backwardPerelmanPairing g b u h) (Ioc 0 (b - a)) :=
    closed_reversed_pairing_continuousOn g hflow Ioc_subset_Icc_self (fun r x => v r x * h r x)
      (hv.continuousOn.mul hh.continuousOn)
  have hd (τ : ℝ) (hτ : τ ∈ Ioo 0 (b - a)) :=
    closed_ricci_weighted_pairing_hasDerivAt g hflow v h (hv.mono hsub) (hh.mono hsub) hheq hτ
  apply antitoneOn_of_deriv_nonpos (convex_Ioc _ _) hc
  · intro τ hτ
    exact (hd τ (by simpa only [interior_Ioc] using hτ)).differentiableAt.differentiableWithinAt
  · intro τ hτ
    have ht : τ ∈ Ioo 0 (b - a) := by simpa only [interior_Ioc] using hτ
    change deriv (fun s => ∫ x, v s x * h s x ∂riemannianVolumeMeasure I M (g (b - s))) τ ≤ 0
    rw [(hd τ ht).deriv]
    apply integral_nonpos
    intro x
    have he := actual_conjugate_perelman_source_nonpos g hab hflow u (hu.mono hsub)
      (fun r hr => hpos r (Ioo_subset_Ioc_self hr)) hueq ht x
    exact mul_nonpos_of_nonpos_of_nonneg he (hhpos τ (Ioo_subset_Ioc_self ht) x)

end RicciFlow.Analysis.Entropy
