/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedModelMinimalKernels
import RicciFlow.VolumeDichotomy.PositiveSourceCanonicalComparison
import RicciFlow.VolumeDichotomy.PositiveSourceIshii
import RicciFlow.VolumeDichotomy.PositiveSourceCompactRestrictions

/-! # Positive-source comparison for the classical pole kernels -/
noncomputable section
open Set MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E M N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Euclidean viscosity comparison gives the positive-source inequality on the
same minimal Markov kernels constructed from the closed flow. Each finite
compact restriction of this family satisfies the weighted source inequality. -/
theorem CandidateCanonicalLimitWitness.exists_minimal_kernel_with_positive_source
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (hIshii : EuclideanIshiiSupersolutionStatement (E := E)) :
    ∃ κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      HasMinimalRescaledPoleKernels hn (fun p t => κ p t) ∧
      (∀ p t, 0 ≤ t → κ p t = Measure.dirac p) ∧
      PositiveSourceDuhamelComparisonStatement hn (fun p t => κ p t) ∧
      ∃ e : DirichletDensityExhaustion (fun p t => κ p t),
        FiniteDirichletSourceComparisonStatement hn (fun p t => κ p t) e := by
  obtain ⟨κ, hprob, hmin, hfuture⟩ := W.exists_minimal_markov_pole_family
  let : ∀ p, IsMarkovKernel (κ p) := hprob
  have H := W.positiveSourceDuhamelComparison_of_ishii κ hmin
    (ishiiHeatSupersolutionStatement_of_euclidean hIshii)
  let e := compactRestrictionsOfKernel κ
  exact ⟨κ, hprob, hmin, hfuture, H, e, finiteSourceComparison_of_positiveSourceComparison e H⟩

end RicciFlow.VolumeDichotomy
