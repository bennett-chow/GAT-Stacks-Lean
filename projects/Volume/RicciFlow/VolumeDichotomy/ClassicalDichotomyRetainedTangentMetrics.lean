/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.SelectedRoundDiagonalFromRetainedMetrics
import RicciFlow.VolumeDichotomy.ClassicalDichotomyClosedTangentComparison
import RicciFlow.VolumeDichotomy.FullBamlerThreeSplitUnitRadius

/-! # The all-centers volume dichotomy from pointed metrics on the selected tangents -/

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

/-- Final all-centers conclusion from the full closed-flow radius estimate,
selfsimilar trajectory regularity and pointed metric comparison along the
retained scalar-limit rows of this classical blow-up. -/
theorem volumeDichotomy_of_full_bamler_and_retained_tangent_metrics
    (h : FourDimensionalShrinker g f) {o : M}
    (B : ClassicalSmoothCanonicalBlowup (N := N) h.normalized o)
    (radius : BamlerCurvatureRadiusStatement E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    (metrics : B.toCanonicalLimitWitness.HasRetainedInteriorTangentMetrics) :
    VolumeDichotomyConclusion g := by
  let W := B.toCanonicalLimitWitness
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have h17 : BamlerUnitSplitStaticStatement E N := radius.toUnitSplitStatic
  have hthree : ClosedPastThreeSplitUnitRegularity E N :=
    radius.toClosedPastThreeSplitUnitRegularity
  have ages : ClosedRegularChartEntropyReference E N :=
    closedRegularChartEntropyReference_of_closed_radii E N h17 hthree
  have line : ClosedFourDimensionalStrongLimitLine E N :=
    closedFourDimensionalStrongLimitLine_of_regular_chart_entropy E N h17 hthree ages
  have geometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N := by
    intro _ _
    exact futureContinuousClosedTangentGeometry_of_selfsimilar_trajectories h17 hthree trajectories
  apply volumeDichotomy_of_classical_blowup_and_rank_one_scalar_limits h B h17 hthree
  intro κ markov compare minimal zero v A conv rank escape scale
  let : ∀ y, IsMarkovKernel (κ y) := markov
  have exclude := zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension
  have pos := W.horizontalSectionalLimits_posSemidef_of_closed_regularity h.dimension zero κ
    compare h17 minimal exclude (mem_sectionalClusterSet_iff.mpr ⟨v,escape,scale,conv⟩)
  obtain ⟨m,_,_,_,hm,_,_,_,floor,_⟩ :=
    W.scalar_scale_cylinders_of_closed_regularity h.dimension zero κ compare h17 minimal exclude
  apply scalar_ratios_of_intrinsic_rank_one_derivatives v
  apply rank_one_derivative_decay_of_subsequential_jets g f h.normalized v hm
    (fun n => floor (v n).center) h.dimension scale pos rank conv
  intro σ strict
  have capture := normalized_round_diagonal_of_retained_tangent_metrics W h.dimension zero κ
    compare h17 exclude minimal line
    (closedTerminalPoleSingularCoverStatement_of_closed_flow_radius_theorems h17 hthree)
    (closedConcentratedRegularSliceComparison_of_regular_pole_ages h17 hthree ages)
    geometry metrics (closedConcentratedRegularSliceExhaustion_of_regular_chart_entropy
      h17 hthree ages) cohnVossenSurface (fun n => v (σ n)) (conv.comp strict.tendsto_atTop)
    (escape.comp strict.tendsto_atTop) (scale.comp strict.tendsto_atTop) pos rank
  exact capture.exists_subsequence_normalized_jets

end RicciFlow.VolumeDichotomy
