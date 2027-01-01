/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCanonicalPropositionFromClosedRadii
import RicciFlow.VolumeDichotomy.HighPowerQuotients
import RicciFlow.VolumeDichotomy.RankOneFrameScalarRatios

/-! # Rank-one scalar reaction limits from the two closed-flow radius theorems -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E M : Type*} {N : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle

open DifferentialGeometry.Analysis.Convex DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates
open scoped Matrix Matrix.Norms.Frobenius BigOperators
variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
  (hdim : Module.finrank ℝ E = 4) {o₀ : M} (hzero : BallVolumeRatioLimit g o₀ 0)
  (κ : M → Kernel ℝ M)
  (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun y t => κ y t))
  (h17 : BamlerUnitSplitStaticStatement E N)
  (hmin : HasMinimalRescaledPoleKernels hn (fun y t => κ y t))
  (hexclude : ZeroAVRCylinderExclusionStatement hn)

include W hdim hzero κ hcompare h17 hmin hexclude

variable
  (hline : ClosedFourDimensionalStrongLimitLine E N)
  (hthree : ClosedPastThreeSplitUnitRegularity E N)
  (hsmooth : ClosedFourDimensionalRegularSliceComparison E N)
  (hgeometry : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
    FutureContinuousClosedTangentGeometryStatement E N)
  (hCMZ : ∀ [CompactSpace N] [NeZero (Module.finrank ℝ E)],
    CMZInteriorRescalingStatement (E := E) (N := N))
  (hCN : CarrilloNiFourDimensionalStatement.{u})
  (hex : ClosedFourDimensionalRegularSliceExhaustion E N)
  (hCV : CohnVossenSurfaceStatement.{u})
include hline hthree hsmooth hgeometry hCMZ hCN hex hCV

/-- The scalar gradient and scalar Laplacian decay on the entire original
rank-one sequence used in the power estimate. -/
theorem CandidateCanonicalLimitWitness.rank_one_scalar_ratios_of_closed_flow_radius_theorems
    (v : ℕ → ScalarSectionalFrame g f) {B : Matrix (Fin 3) (Fin 3) ℝ}
    (hB : Tendsto (fun n => (v n).matrix) atTop (𝓝 B)) (hrank : B.rank = 1)
    (hf : Tendsto (fun n => f (v n).center) atTop atTop)
    (hq : Tendsto (fun n => metricScalarAt g (v n).center / f (v n).center) atTop (𝓝 0)) :
    Tendsto (fun n => scalarGradientRatio g (v n).center) atTop (𝓝 0) ∧
      Tendsto (fun n => |laplacian (LeviCivita g) g (metricScalarAt g) (v n).center| /
        metricScalarAt g (v n).center ^ 2) atTop (𝓝 0) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  have hdecay := ((proposition_2_2_of_closed_flow_radius_theorems W hdim hzero κ hcompare h17
    hexclude hmin hline hthree hsmooth hgeometry hCMZ hCN hex hCV v hB hf hq).2 hrank).1
  exact scalar_ratios_of_intrinsic_rank_one_derivatives v hdecay

end RicciFlow.VolumeDichotomy
