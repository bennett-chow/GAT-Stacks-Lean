/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClassicalDichotomyRankOneScalarLimits
import RicciFlow.VolumeDichotomy.ClosedStrongLimitLineAtRegularEntropy
import RicciFlow.VolumeDichotomy.Proposition22SelectedNativeExhaustion
import RicciFlow.VolumeDichotomy.ClosedTangentGeometryFromGoodClosedLimits
import RicciFlow.VolumeDichotomy.ClosedRadiiScalarBaseMoment
import RicciFlow.VolumeDichotomy.ClosedRadiiSignedSwitchingBand

/-! # The all-centers dichotomy using compact exhaustion of the selected closed limit -/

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

/-- On a classical singularity model, the selected limit supplies its own compact
comparison domains and their kernel masses throughout the rank-one argument. -/
theorem volumeDichotomy_of_classical_blowup_and_selected_tangent_inputs
    (h : FourDimensionalShrinker g f) {o : M}
    (B : ClassicalSmoothCanonicalBlowup (N := N) h.normalized o)
    (h17 : BamlerUnitSplitStaticStatement E N)
    (ages : ClosedRegularChartEntropyReference E N)
    (trajectories : ClosedSelfsimilarTrajectoryRegularityStatement E N)
    (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      CMZInteriorRescalingStatement (E := E) (N := N))
    (hthree : ClosedPastThreeSplitUnitRegularity E N) : VolumeDichotomyConclusion g := by
  let W := B.toCanonicalLimitWitness
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [h.dimension]; decide⟩
  have line : ClosedFourDimensionalStrongLimitLine E N :=
    closedFourDimensionalStrongLimitLine_of_regular_chart_entropy E N h17 hthree ages
  have geometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
      FutureContinuousClosedTangentGeometryStatement E N := by
    intro _ _
    exact futureContinuousClosedTangentGeometry_of_selfsimilar_trajectories h17 hthree trajectories
  apply volumeDichotomy_of_classical_blowup_and_rank_one_scalar_limits h B h17 hthree
  intro κ _ compare minimal zero v A conv rank escape scale
  have prop := proposition_2_2_of_selected_regular_chart_entropy W h.dimension
    zero κ compare h17 (zeroAVRCylinderExclusion_of_shrinker h.normalized h.dimension)
    minimal line hthree ages geometry hCMZ carrilloNiFourDimensional cohnVossenSurface
    v conv escape scale
  exact scalar_ratios_of_intrinsic_rank_one_derivatives v ((prop.2 rank).1)

end RicciFlow.VolumeDichotomy
