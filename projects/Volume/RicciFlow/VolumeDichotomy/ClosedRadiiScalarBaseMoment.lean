/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRadiiScalarBase
import RicciFlow.VolumeDichotomy.ClosedPastRadiusMomentConsumer
import RicciFlow.VolumeDichotomy.ClosedMovingBallWitnessMoment

/-! # The scalar-base weight and curvature moment on the same closed-source witness -/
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
  (κ : M → Kernel ℝ M) [∀ y, IsMarkovKernel (κ y)]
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

/-- The same two closed-flow radius inputs supply both the one-slice
curvature moment and the rank-one sign used by the scalar-base weight. -/
theorem CandidateCanonicalLimitWitness.scalar_base_with_moment_of_closed_radius_theorems :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ s, 0 < h s) →
        (∃ c : ℝ, 0 < c ∧ ∀ s ≥ 3, h s = c * s ^ (-p)) →
        ∃ U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ScalarBaseEstimate g f p h U := by
  have moment : BamlerPastCurvatureMomentStatement E N :=
    bamlerPastCurvatureMoment_of_splitStatic_and_threeSplit h17 hthree
  exact W.scalar_base_estimate_of_closed_radius_theorems hdim hzero κ hcompare h17 hmin
    hexclude hline hthree hsmooth hgeometry hCMZ hCN hex hCV
    (W.liWangBallMoment_of_bamler_past_integral moment)

end RicciFlow.VolumeDichotomy
