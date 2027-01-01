/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BamlerSplitStaticRegularity
import RicciFlow.VolumeDichotomy.PengLuCompactnessTheorem
import RicciFlow.VolumeDichotomy.ClosedModelMinimalKernelRegularity

/-! # Uniform regularity on the model from the closed split/static theorem -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Analysis.Heat.SmoothKernel
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.CheegerGromovCompactness
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} {N : Type u} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M]
  [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Every prescribed minimal family on the model has one regularity tolerance.
The argument uses Peng Lu’s compactness and the Euclidean parabolic Weyl theorem. -/
theorem CandidateCanonicalLimitWitness.uniform_regularity_of_closed_split_static
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (κ : M → Kernel ℝ M) (hmin : HasMinimalRescaledPoleKernels hn (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε :=
  W.liWangRegularity_of_bamler_split_static κ hmin h17 (pengLu_conjugate_kernel_compactness E M N)

/-- The classical closed-source witness supplies one minimal probability family,
and then one tolerance for every center, scale and admissible coordinate. -/
theorem CandidateCanonicalLimitWitness.exists_uniform_regular_model_kernel_of_closed_split_static
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (h17 : BamlerUnitSplitStaticStatement E N) :
    ∃ κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      HasMinimalRescaledPoleKernels hn (fun p t => κ p t) ∧
      (∀ p t, 0 ≤ t → κ p t = Measure.dirac p) ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun p t => κ p t) ε := by
  obtain ⟨κ, ⟨hprob, hmin, hfut⟩, _⟩ := W.existsUnique_minimal_markov_pole_family
  exact ⟨κ, hprob, hmin, hfut, W.uniform_regularity_of_closed_split_static κ hmin h17⟩

end RicciFlow.VolumeDichotomy
