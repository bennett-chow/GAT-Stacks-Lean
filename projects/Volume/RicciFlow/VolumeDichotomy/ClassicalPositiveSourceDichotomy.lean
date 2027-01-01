/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalSmoothBlowup
import RicciFlow.VolumeDichotomy.ClosedMinimalPastDichotomy
import RicciFlow.VolumeDichotomy.PositiveSourceCompactRestrictions

/-! # Volume dichotomy for a classical pointed smooth blow-up -/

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

/-- The same closed flow and pointed spatial embeddings give the model witness.
Global positive-source comparison provides the finite estimates on compact
restrictions of the chosen kernel. The remaining geometric and analytic
hypotheses are explicit. -/
theorem volumeDichotomy_of_classical_blowup_and_positive_source
    (h : FourDimensionalShrinker g f) {o : M}
    (B : ClassicalSmoothCanonicalBlowup (N := N) h.normalized o)
    (κ : M → Kernel ℝ M)
    (hsource : PositiveSourceDuhamelComparisonStatement h.normalized (fun x t => κ x t))
    (h17 : BamlerUnitSplitStaticStatement E N)
    (hcut : HasCompactHeatCoordinateApproximation h.normalized (fun x t => κ x t))
    (hmin : HasMinimalRescaledPoleKernels h.normalized (fun y t => κ y t))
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
    (hBamler : BamlerPastCurvatureMomentStatement E N)
    (hPDE : AmbientSolitonCurvatureEquation g f) : VolumeDichotomyConclusion g := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  let W := B.toCanonicalLimitWitness
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  let e := compactRestrictionsOfKernel κ'
  have hfinite := finiteSourceComparison_of_positiveSourceComparison e (hsource.pastDirac κ)
  exact volumeDichotomy_of_compact_heat_tests_and_minimal_past_kernel h W κ' e hfinite h17
    (hcut.congr_past (fun x t ht => (pastDiracKernel_apply_of_neg (κ x) x ht).symm))
    (hmin.pastDiracKernel κ) hline hcodim hsmooth hgeometry hcharts hCMZ hex hBamler hPDE

end RicciFlow.VolumeDichotomy
