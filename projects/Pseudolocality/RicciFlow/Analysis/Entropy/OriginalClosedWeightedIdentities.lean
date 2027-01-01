/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow, Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Entropy.ClosedPerelmanIdentity
import RicciFlow.Analysis.Entropy.ClosedPerelmanMonotonicity
import RicciFlow.Analysis.Entropy.ConjugateEntropySource
import RicciFlow.Analysis.Entropy.BackwardPairings
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import DifferentialGeometry.Geometry.Operator.Gradient.NormSquared

/-! # Exact signed entropy derivative for arbitrary conjugate densities -/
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

/-- Revision 48's full original closed weighted identities for arbitrary
positive conjugate solutions and arbitrary signed backward heat weights.
Mass one is unnecessary: the actual signed test mass is retained in every term.
The oldest positive backward face is retained for constancy and monotonicity. -/
theorem original_closed_weighted_identities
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
      (-laplacian (LeviCivita (g (b - τ))) (g (b - τ)) (h τ) x) τ) :
    (∀ s ∈ Ioc 0 (b - a), ∀ t ∈ Ioc 0 (b - a),
      backwardMassPairing g b u h s = backwardMassPairing g b u h t) ∧
    (∀ τ ∈ Ioo 0 (b - a),
      let f := perelmanPotential (Module.finrank ℝ E) τ (u τ)
      HasDerivAt (backwardEntropyPairing g b u h)
        ((∫ x, ((g (b - τ)).inner x (gradientFun (g (b - τ)) f x)
          (gradientFun (g (b - τ)) f x) + metricScalarAt (g (b - τ)) x) * u τ x * h τ x
          ∂riemannianVolumeMeasure I M (g (b - τ))) -
          (Module.finrank ℝ E : ℝ) / (2 * τ) * backwardMassPairing g b u h τ) τ) ∧
    (∀ τ ∈ Ioo 0 (b - a), backwardPerelmanPairing g b u h τ =
      τ * deriv (backwardEntropyPairing g b u h) τ + backwardEntropyPairing g b u h τ -
        (Module.finrank ℝ E : ℝ) / 2 * backwardMassPairing g b u h τ -
        2 * τ * backwardLaplacianPairing g b u h τ) ∧
    ((∀ τ ∈ Ioc 0 (b - a), ∀ x, 0 ≤ h τ x) →
      AntitoneOn (backwardPerelmanPairing g b u h) (Ioc 0 (b - a))) := by
  have hsub : Ioo (0 : ℝ) (b - a) ×ˢ (univ : Set M) ⊆ Ioc 0 (b - a) ×ˢ univ :=
    Set.prod_mono Ioo_subset_Ioc_self Subset.rfl
  refine ⟨fun _ hs _ ht => closed_conjugate_mass_constant_Ioc g hflow u h hu hh hueq hheq hs ht,
    ?_, ?_, ?_⟩
  · exact fun _ hτ => closed_entropy_pairing_hasDerivAt g hab hflow u h
      (hu.mono hsub) (hh.mono hsub) (fun r hr => hpos r (Ioo_subset_Ioc_self hr)) hueq hheq hτ
  · exact fun _ hτ => closed_perelman_pairing_eq_entropy_deriv g hab hflow u h
      (hu.mono hsub) (hh.mono hsub) (fun r hr => hpos r (Ioo_subset_Ioc_self hr)) hueq hheq hτ
  · exact closed_perelman_pairing_antitoneOn g hab hflow u h hu hh hpos hueq hheq

end RicciFlow.Analysis.Entropy
