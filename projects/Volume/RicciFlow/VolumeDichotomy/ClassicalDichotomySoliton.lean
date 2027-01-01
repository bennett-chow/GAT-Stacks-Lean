/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalDichotomyLocalHeat
import RicciFlow.VolumeDichotomy.AmbientSolitonCurvature
import RicciFlow.VolumeDichotomy.EuclideanParabolicWeyl

/-! # The classical volume dichotomy using proved soliton and Weyl identities -/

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
  [T2Space N] [SigmaCompactSpace N] [ConnectedSpace N] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The all-centers volume dichotomy for a classical closed-flow blow-up.
The normalized soliton curvature identity and Euclidean parabolic Weyl theorem
are supplied by their proofs. The remaining comparison, closed-flow and tangent
geometry hypotheses are explicit. -/
theorem volumeDichotomy_of_classical_blowup_and_local_comparison
    (h : FourDimensionalShrinker g f) {o : M}
    (B : ClassicalSmoothCanonicalBlowup (N := N) h.normalized o)
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hIshii : EuclideanIshiiSupersolutionStatement (E := E))
    (hline : ClosedFourDimensionalStrongLimitLine E N)
    (hcodim : ClosedFourDimensionalSingularDimension E N)
    (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
    (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N)
    (hcharts : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedLimitRegularSliceExistenceStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
    (hBamler : BamlerPastCurvatureMomentStatement E N) : VolumeDichotomyConclusion g := by
  exact volumeDichotomy_of_classical_blowup_and_local_heat h B h17
    (euclideanSmoothParabolicWeyl (E := E)) hIshii hline hcodim hsmooth hgeometry hcharts
    hCMZ hex hBamler
    (ambientSolitonCurvatureEquation_of_normalizedGradientRicciSoliton h.normalized)

end RicciFlow.VolumeDichotomy
