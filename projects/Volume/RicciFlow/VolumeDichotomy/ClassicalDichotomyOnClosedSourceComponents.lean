/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalBlowupOnAConnectedSource
import RicciFlow.VolumeDichotomy.ClassicalDichotomyFromBamlerProposition171

/-! # The all-centers volume dichotomy for an arbitrary closed source -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

universe u
variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]
  [SigmaCompactSpace M] {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [ConnectedSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The manuscript's classical source may be disconnected. On a subsequence the pointed
smooth comparison takes values in one compact connected component. The full closed-flow
Proposition 17.1 is used on that component. -/
theorem volumeDichotomy_of_full_bamler_on_closed_source_components
    (h : FourDimensionalShrinker g f) {o : M}
    (B : ClassicalSmoothCanonicalBlowup (N := N) h.normalized o)
    (radius : ∀ U : TopologicalSpace.Opens N, IsClopen (U : Set N) →
      ConnectedSpace U → BamlerCurvatureRadiusStatement E U) :
    VolumeDichotomyConclusion g := by
  obtain ⟨U,hc,C,_,connected,clopen,_⟩ := B.exists_connected_presentation
  let : CompactSpace U := ⟨hc⟩
  let : ConnectedSpace U := connected
  exact volumeDichotomy_of_full_bamler_proposition_17_1 h C (radius U clopen connected)

end RicciFlow.VolumeDichotomy
