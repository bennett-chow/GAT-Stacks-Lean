/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ConjugateMinimalTransportRescaled
import RicciFlow.VolumeDichotomy.ClosedForwardHeatActual

/-! # Existence of the chosen minimal kernel on a classical model -/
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

/-- The closed-source witness supplies bounded forward solutions on every
interior band. A single kernel family realizes the prescribed rescalings at
all poles, with minimal positive density and probability mass one. -/
theorem CandidateCanonicalLimitWitness.exists_minimal_markov_pole_family
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o) :
    ∃ κ : M → Kernel ℝ M, (∀ p, IsMarkovKernel (κ p)) ∧
      HasMinimalRescaledPoleKernels hn (fun p t => κ p t) ∧
      ∀ p t, 0 ≤ t → κ p t = Measure.dirac p := by
  apply W.exists_markov_minimal_rescaled_pole_kernels
  intro b hb a ha φ hφ hcompact hrange
  exact W.closedForward_exists_bounded_solution zero_lt_one ha.2 zero_lt_one hφ hcompact hrange

end RicciFlow.VolumeDichotomy
