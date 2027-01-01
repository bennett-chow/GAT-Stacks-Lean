/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedAmbientDichotomyEndpoint
import RicciFlow.VolumeDichotomy.MinimalConjugatePastProposition22Variants
import RicciFlow.VolumeDichotomy.ClosedCanonicalCurvatureAtScalarScale

/-! # Closed-model volume dichotomy from the chosen minimal past kernel -/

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

/-- Recover probability and retain the finite Dirichlet weights and domains for the
same chosen past kernel throughout the combined volume dichotomy proof. -/
theorem volumeDichotomy_of_minimal_past_kernel
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M)
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      LiWangRegularityStatement h.normalized (fun x t => κ x t) ε)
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
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  obtain ⟨ε, hε, hε₁, hregular⟩ := hreg
  have heq (x : M) (t : ℝ) (ht : t < 0) : κ x t = κ' x t :=
    (pastDiracKernel_apply_of_neg (κ x) x ht).symm
  exact volumeDichotomy_of_closed_model_and_ambient_curvature h W κ' (e.pastDirac κ)
    (hfinite.pastDirac κ e) ⟨ε,hε,hε₁,hregular.congr_past heq⟩ (hmin.pastDiracKernel κ)
    hline hcodim hsmooth hgeometry hcharts hCMZ hex hBamler hPDE

/-- Alternate endpoint with the closed split/static theorem and the remaining
compact approximation for every admissible coordinate stated separately. -/
theorem volumeDichotomy_of_compact_heat_tests_and_minimal_past_kernel
    (h : FourDimensionalShrinker g f) {o : M}
    (W : CandidateCanonicalLimitWitness (N := N) g f h.normalized o)
    (κ : M → Kernel ℝ M)
    (e : DirichletDensityExhaustion (fun x t => κ x t))
    (hfinite : FiniteDirichletSourceComparisonStatement h.normalized (fun x t => κ x t) e)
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
  let κ' := fun x => pastDiracKernel (κ x) x
  let : ∀ x, IsMarkovKernel (κ' x) := fun x => W.minimal_pastDiracKernel_isMarkov κ hmin x
  have heq (x : M) (t : ℝ) (ht : t < 0) : κ x t = κ' x t :=
    (pastDiracKernel_apply_of_neg (κ x) x ht).symm
  have hreg := W.liWangRegularity_of_compact_heat_coordinate_approximation h17
    (pengLu_conjugate_kernel_compactness E M N) (fun x t => κ' x t) (fun _ _ => inferInstance)
    (hmin.pastDiracKernel κ) (hcut.congr_past heq)
  obtain ⟨ε,hε,hsmall,hr⟩ := hreg
  exact volumeDichotomy_of_minimal_past_kernel h W κ e hfinite
    ⟨ε,hε,hsmall,hr.congr_past (fun x t ht => (heq x t ht).symm)⟩ hmin
    hline hcodim hsmooth hgeometry hcharts hCMZ hex hBamler hPDE

end RicciFlow.VolumeDichotomy
