/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalDichotomyOnClosedSourceComponents
import RicciFlow.VolumeDichotomy.ClassicalBlowupUnderParabolicScale
import RicciFlow.VolumeDichotomy.VolumeHomothety
import RicciFlow.VolumeDichotomy.CanonicalMetricNormalizationScaling

/-! # The all-centers volume dichotomy in the original shrinker scale -/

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

/-- For any positive shrinking rate, a classical pointed singularity model on a closed
flow has positive quartic asymptotic volume ratio or at most quadratic growth at each
center. The source may be disconnected, and its prescribed blow-up scales are arbitrary. -/
theorem volumeDichotomy_of_classical_shrinking_model
    (dim : Module.finrank ℝ E = 4) (noncompact : ¬ IsCompact (univ : Set M))
    {σ : ℝ} (hσ : 0 < σ) (complete : RiemannianMetricComplete g)
    (sol : gradientRicciSoliton g f σ) {o : M}
    (B : ClassicalSmoothFlowBlowup (N := N) (canonicalMetricFamily g f σ complete sol) o)
    (radius : ∀ U : TopologicalSpace.Opens N, IsClopen (U : Set N) →
      ConnectedSpace U → BamlerCurvatureRadiusStatement E U) :
    VolumeDichotomyConclusion g := by
  obtain ⟨C,hn,family⟩ := exists_normalized_canonicalMetricFamily_scaling g f σ complete sol hσ
  let h : FourDimensionalShrinker (scaleMetric σ hσ g)
      (f + ContMDiffMap.const (C / σ)) := ⟨dim, inferInstance, noncompact, hn⟩
  exact (volumeDichotomyConclusion_scaleMetric_iff dim g σ hσ).mp
    (volumeDichotomy_of_full_bamler_on_closed_source_components h
      (B.toNormalized σ hσ hn (fun t _ => family t)) radius)

end RicciFlow.VolumeDichotomy
