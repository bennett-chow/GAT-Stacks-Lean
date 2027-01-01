/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRadiiHighPowerWeight
import RicciFlow.VolumeDichotomy.ClassicalCanonicalSignedScalarBase

/-! # The scalar-base estimate on a classical four-dimensional singularity model -/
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

/-- The signed scalar base uses the rank-one derivative limits and one ball moment. -/
theorem CandidateCanonicalLimitWitness.scalar_base_estimate_of_rank_one_scalar_limits
    (ratios : RankOneFrameScalarLimits g f)
    (hball : LiWangBallMomentStatement g f) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ s, 0 < h s) →
        (∃ c : ℝ, 0 < c ∧ ∀ s ≥ 3, h s = c * s ^ (-p)) →
        ∃ U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ScalarBaseEstimate g f p h U := by
  obtain ⟨p₁,C,hp₁,hC,hpower⟩ := W.high_power_scalar_weight_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hmin hexclude ratios
  refine ⟨min p₁ (1/2),lt_min hp₁ (by norm_num),?_⟩
  intro p hp hsmall h hh hhpos htail
  obtain ⟨c,hc,hctail⟩ := htail
  have hp1 : p < 1 := lt_of_le_of_lt (hsmall.trans (min_le_right _ _)) (by norm_num)
  obtain ⟨F,hF⟩ := hpower p hp (hsmall.trans (min_le_left _ _))
  apply W.signed_scalar_base_estimate_of_exterior_sign hdim hzero κ hcompare h17 hmin hexclude
    hball hp hp1 h hh hhpos hc hctail
  refine ⟨F,?_⟩
  intro x hx hS hcut T hT
  have hb := (hF h c hc hctail x T hx hS.le hcut hT).1
  exact hb.trans (mul_nonpos_of_nonpos_of_nonneg (by linarith : -(p/8) ≤ 0)
    (by
      have hS₀ : 0 ≤ metricScalarAt g x := by linarith
      exact mul_nonneg (mul_nonneg (hhpos _).le (div_nonneg hS₀ (by norm_num))) hS₀))

include hline hthree hsmooth hgeometry hCMZ hCN hex hCV in
/-- The actual scalar-base estimate follows from canonical coordinates,
including the high-scalar sign. The exponent threshold precedes the
multiplier, and the same produced weight works for every temperature. -/
theorem CandidateCanonicalLimitWitness.scalar_base_estimate_of_closed_radius_theorems
    (hball : LiWangBallMomentStatement g f) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ p : ℝ, 0 < p → p ≤ p₀ →
      ∀ (h : ℝ → ℝ), ContDiff ℝ ∞ h → (∀ s, 0 < h s) →
        (∃ c : ℝ, 0 < c ∧ ∀ s ≥ 3, h s = c * s ^ (-p)) →
        ∃ U : C^∞⟮𝓘(ℝ, E), M; ℝ⟯, ScalarBaseEstimate g f p h U := by
  apply W.scalar_base_estimate_of_rank_one_scalar_limits
    hdim hzero κ hcompare h17 hmin hexclude _ hball
  exact W.rank_one_scalar_ratios_of_closed_flow_radius_theorems
    hdim hzero κ hcompare h17 hmin hexclude hline hthree hsmooth hgeometry hCMZ hCN hex hCV

end RicciFlow.VolumeDichotomy
