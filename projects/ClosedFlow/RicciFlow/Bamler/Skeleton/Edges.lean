/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Skeleton.Nodes
import RicciFlow.Analysis.Heat.Evolving.L1Poincare
import RicciFlow.Analysis.Heat.Evolving.LpPoincareAboveTwo
import RicciFlow.Analysis.Heat.Evolving.ParabolicBall
import RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood
import RicciFlow.Analysis.Heat.Evolving.Poincare
import RicciFlow.Analysis.Heat.Evolving.WassersteinContraction
import RicciFlow.Analysis.InnerProductSpace.BoundedOrthonormalFamily
import RicciFlow.Analysis.Manifold.Coarea.FiberChartOfAmbientChart
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.PointedPerelman
import RicciFlow.Bamler.Entropy.PointedPerelmanEndpoints
import RicciFlow.Bamler.Entropy.Signs
import RicciFlow.Bamler.Entropy.SmallTime
import RicciFlow.Bamler.MetricFlow.PointConvergenceCover
import RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood
import RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass
import RicciFlow.Bamler.Structure.AlmostScalarMonotonicity
import RicciFlow.Bamler.Structure.CanonicalSplittingRegularity
import RicciFlow.Bamler.Structure.CanonicalStrongSplittingRegularity
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMass
import RicciFlow.Bamler.Structure.CommonAlmostEuclideanSplitting
import RicciFlow.Bamler.Structure.ContinuousEventualOriginalRadiusSublevelCover
import RicciFlow.Bamler.Structure.ContinuousOriginalRadiusSublevelCover
import RicciFlow.Bamler.Structure.ContinuousStrongQuantitativeLimitCover
import RicciFlow.Bamler.Structure.DistanceExpansion
import RicciFlow.Bamler.Structure.EntropyRigidityScaleOne
import RicciFlow.Bamler.Structure.ExponentialPotential
import RicciFlow.Bamler.Structure.GradientAlmostConstantContinuousConstruction
import RicciFlow.Bamler.Structure.OriginalRadiusNullity
import RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointProof
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence
import RicciFlow.Bamler.Structure.ParabolicNeighborhoodLocalizedCover
import RicciFlow.Bamler.Structure.ParabolicPreparationCover
import RicciFlow.Bamler.Structure.PrescribedOriginalRadiusNullity
import RicciFlow.Bamler.Structure.Prop173AreaAssembly
import RicciFlow.Bamler.Structure.Prop173ConeCompleteness
import RicciFlow.Bamler.Structure.Prop173ConeFiberPoints
import RicciFlow.Bamler.Structure.Prop173ConeLink
import RicciFlow.Bamler.Structure.Prop173Corollaries
import RicciFlow.Bamler.Structure.Prop173EveryScale
import RicciFlow.Bamler.Structure.Prop173FactorTen
import RicciFlow.Bamler.Structure.Prop173Normalization
import RicciFlow.Bamler.Structure.Prop173PassingPoint
import RicciFlow.Bamler.Structure.Prop173Skeleton
import RicciFlow.Bamler.Structure.Prop17ConeChartsReduction
import RicciFlow.Bamler.Structure.Prop17LinkMassReduction
import RicciFlow.Bamler.Structure.ScaleNormalizedPreparationCover
import RicciFlow.Bamler.Structure.ScaleNormalizedStratificationCover
import RicciFlow.Bamler.Structure.SelectedFiberSliceChart
import RicciFlow.Bamler.Structure.SelectedOriginalRadiusNullity
import RicciFlow.Bamler.Structure.SelfsimilarForward
import RicciFlow.Bamler.Structure.SliceChartC1Approximation
import RicciFlow.Bamler.Structure.SliceChartGramPointAssembly
import RicciFlow.Bamler.Structure.SliceChartOscillation
import RicciFlow.Bamler.Structure.Splitting
import RicciFlow.Bamler.Structure.StrongQuantitativeLimitStratum
import RicciFlow.Bamler.Structure.TwoPoleAlmostStatic
import RicciFlow.Bamler.Structure.UnitSurfaceOnlyRegularityGeneral
import RicciFlow.Bamler.Variance.CenterBallConcentration
import RicciFlow.Bamler.Variance.Centers
import RicciFlow.Bamler.Variance.KernelBound
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.MeasureTheory.MetricVarianceComparison
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelector
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaUnconditional
import RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardDerivative
import RicciFlow.Bamler.Structure.IntervalExponentialPotentialAllDimensions
import RicciFlow.Bamler.Structure.NashVariation
import RicciFlow.Bamler.Structure.Prop173FrontierArea
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Bamler.Structure.Prop17ConeEngineAssembly
import RicciFlow.Bamler.Structure.Prop17SplitConeAreaOne
import RicciFlow.Bamler.Structure.SliceChartGramPointKernelMass
import RicciFlow.Bamler.Structure.SliceChartInteriorDerivative
import RicciFlow.Bamler.Structure.WorkingAssumption
import RicciFlow.Checks.ClaudeC.ConeEngineApplication005
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularity
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelectorRows
import RicciFlow.Bamler.Structure.CodimTwoAlmostStatic
import RicciFlow.Bamler.Structure.CodimTwoStaticCone
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.ConeLimitEngineTimeShift
import RicciFlow.Bamler.Structure.ConeLimitRowCompactness
import RicciFlow.Bamler.Structure.EpsRegCodimTwo
import RicciFlow.Bamler.Structure.AlmostLinearGaussianTail
import RicciFlow.Bamler.Structure.IntervalAlmostScalarMonotonicityAllDimensions
import RicciFlow.Bamler.Structure.Prop171Assembly
import RicciFlow.Bamler.Structure.Prop173FactorTenImprovement
import RicciFlow.Bamler.Structure.Prop173FloorChordsProof
import RicciFlow.Bamler.Structure.ScalarSolitonL1Psi
import RicciFlow.Bamler.Structure.SliceChartComposed
import RicciFlow.Bamler.Structure.SliceChartGramPointOscillation
import RicciFlow.Bamler.Structure.SliceChartGramTimeDerivative
import RicciFlow.Bamler.Structure.SliceChartKernelPointwiseLower
import RicciFlow.Bamler.Structure.SliceChartUniformChart
import RicciFlow.Bamler.Structure.WorkingAssumptionThree
import RicciFlow.Checks.ClaudeC.ConeEngineApplication006
import RicciFlow.Checks.ClaudeC.ConeEngineApplication008
import RicciFlow.Bamler.Structure.CodimTwoFrontier
import RicciFlow.Bamler.Structure.CodimTwoSelfsimilarRescaling
import RicciFlow.Bamler.Structure.Prop173FactorTenEntropy
import RicciFlow.Bamler.Structure.ConeLimitRadialIdentities
import RicciFlow.Bamler.Structure.ConeLimitHessianCone
import RicciFlow.Bamler.Structure.SliceChartUniformChartRiemannian
import RicciFlow.Bamler.Structure.IntervalSelfsimilarAllDimensions
import RicciFlow.Bamler.Structure.IntervalAlmostSolitonIdentitiesPositiveTolerance
import RicciFlow.Bamler.Structure.AlmostSolitonIdentities
import RicciFlow.Bamler.Structure.IntervalWeightedComparisonAllDimensions
import RicciFlow.Bamler.Structure.ConeLimitProperShells
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalar
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric
import RicciFlow.Bamler.Structure.Prop173FactorTenScaling
import RicciFlow.Bamler.Structure.Prop173FrontierFour
import RicciFlow.Bamler.Structure.CodimTwoHalfSpaceDegree
import RicciFlow.Bamler.Structure.CodimTwoConeSliceLimit
import RicciFlow.Bamler.Structure.CodimTwoBadRowSource
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarGeneric
import RicciFlow.Bamler.Structure.CodimTwoGoodRegion
import RicciFlow.Bamler.Structure.ConeLimitRadialWindow
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice
import RicciFlow.Bamler.Structure.ConeLimitConeOrientation
import RicciFlow.Bamler.Structure.ConeLimitStaticPropagation
import RicciFlow.Bamler.Structure.WeakToStrongCloseness
import RicciFlow.Bamler.Structure.ImproveCoordinate
import RicciFlow.Bamler.Structure.ImproveCoordinateClaim
import RicciFlow.Bamler.Structure.ImproveCoordinateProof
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderTwo
import RicciFlow.Bamler.Structure.StdParabolicInteriorOrderThree
import RicciFlow.Bamler.Structure.SliceChartNormalOscillation
import RicciFlow.Bamler.Structure.SliceChartTopComposed
import RicciFlow.Bamler.Structure.AlmostRadialStrongExtension
import RicciFlow.Bamler.Structure.AlmostRadialConstruction
import RicciFlow.Bamler.Structure.IntervalDistanceExpansionAllDimensions
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticOriginal
import RicciFlow.Bamler.Structure.TwoPoleAlmostStaticScale
import RicciFlow.Bamler.Structure.AlmostEuclideanSplittingOriginal
import RicciFlow.Bamler.Structure.AlmostEuclideanSplittingScale
import RicciFlow.Bamler.Structure.IntervalImprovedL2AllDimensions
import RicciFlow.Bamler.Structure.ImprovedL2
import RicciFlow.Bamler.Structure.StrongSplittingProperties
import RicciFlow.Checks.ClaudeC.ConeEngineApplication009
import RicciFlow.Checks.ClaudeC.ConeEngineApplication010

/-! # Bamler III skeleton SK1: pinned reductions and proofs

Coordinator-owned. For each `proves`/`conditional` Lean entry of `LEDGER.json`
(revision SK1) whose declaration exists in this checkout, a theorem
`SK.proof_<NodeId>` (ledger role `proves`) or `SK.edge_<NodeId>` (role `conditional`)
restates the existing theorem's type verbatim, with every named node statement
replaced by its `SK` abbreviation, and is proved by that theorem. Each block repeats
the source file's opens, variables and local instances so that the restated type
elaborates in the same context.
-/

set_option autoImplicit false
open RicciFlow.Bamler.Skeleton

-- Prop4.17 (proves)
--   from `RicciFlow.Analysis.Heat.Evolving.WassersteinContraction`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal NNReal
open DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless] [PreconnectedSpace M]
private local instance skI1 : MeasurableSpace M := borel M
private local instance skI2 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.17` (label `Prop_monotonicity_W1`, TeX line 1685). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.IsConjugateHeatProbability.wassersteinOne_mono` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_17
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    {k₁ k₂ : ℝ → M → ℝ} {ν₁ ν₂ : ℝ → ProbabilityMeasure M}
    (hν₁ : IsConjugateHeatProbability g a b k₁ ν₁)
    (hν₂ : IsConjugateHeatProbability g a b k₂ ν₂)
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hab : a ≤ b)
    (hSR : ∀ q ∈ Ioo a b, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q) :
    riemannianWassersteinOne (g a) (ν₁ a) (ν₂ a) ≤
      riemannianWassersteinOne (g b) (ν₁ b) (ν₂ b) :=
  RicciFlow.Analysis.Heat.Evolving.IsConjugateHeatProbability.wassersteinOne_mono hν₁ hν₂ hK hg
    hab hSR
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Lem4.19 (proves)
--   from `RicciFlow.MeasureTheory.MetricVarianceComparison`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
section Bounded
variable [BoundedSpace X]
/-- Ledger `Lem4.19` (label `none`, TeX line 1710). Restates the type of
`MeasureTheory.sqrt_metricVariance_triangle` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_19
    (μ ξ ν : ProbabilityMeasure X) :
    Real.sqrt (metricVariance (μ : Measure X) (ν : Measure X)).toReal ≤
      Real.sqrt (metricVariance (μ : Measure X) (ξ : Measure X)).toReal +
        Real.sqrt (metricVariance (ξ : Measure X) (ν : Measure X)).toReal :=
  MeasureTheory.sqrt_metricVariance_triangle μ ξ ν
end Bounded
end MeasureTheory
end
end

-- Lem4.19 (proves)
--   from `RicciFlow.MeasureTheory.MetricVarianceComparison`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
section Bounded
variable [BoundedSpace X]
/-- Ledger `Lem4.19` (label `none`, TeX line 1710). Restates the type of
`MeasureTheory.ProbabilityMeasure.wassersteinOne_toReal_le_sqrt_metricVariance` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_19_2
    (μ ν : ProbabilityMeasure X) :
    (ProbabilityMeasure.wassersteinOne μ ν).toReal ≤
      Real.sqrt (metricVariance (μ : Measure X) (ν : Measure X)).toReal :=
  MeasureTheory.ProbabilityMeasure.wassersteinOne_toReal_le_sqrt_metricVariance μ ν
end Bounded
end MeasureTheory
end
end

-- Lem4.19 (proves)
--   from `RicciFlow.MeasureTheory.MetricVarianceComparison`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X]
section Bounded
variable [BoundedSpace X]
/-- Ledger `Lem4.19` (label `none`, TeX line 1710). Restates the type of
`MeasureTheory.sqrt_metricVariance_le_wassersteinOne_toReal_add` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_19_3
    (μ ν : ProbabilityMeasure X) :
    Real.sqrt (metricVariance (μ : Measure X) (ν : Measure X)).toReal ≤
      (ProbabilityMeasure.wassersteinOne μ ν).toReal +
        Real.sqrt (metricVariance (μ : Measure X) (μ : Measure X)).toReal +
        Real.sqrt (metricVariance (ν : Measure X) (ν : Measure X)).toReal :=
  MeasureTheory.sqrt_metricVariance_le_wassersteinOne_toReal_add μ ν
end Bounded
end MeasureTheory
end
end

-- Prop4.20 (proves)
--   from `RicciFlow.Bamler.Variance.KernelBound`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance skI3 : MeasurableSpace M := borel M
private local instance skI4 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.20` (label `Prop_monotonicity_Var`, TeX line 1720). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel.metricVariance_bound` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_20
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x y : M) :
    (riemannianMetricVariance (g s) (conjugateKernelMeasure g K t x s)
      (conjugateKernelMeasure g K t y s)).toReal ≤
      (riemannianEDistOf (g t) x y).toReal ^ 2 +
        (4 + (Module.finrank ℝ E - 1 : ℕ) * Real.pi ^ 2 / 2) * (t-s) :=
  RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel.metricVariance_bound hK hg hSR has hst
    htb x y
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Lem4.23 (proves)
--   from `RicciFlow.Bamler.Variance.Centers`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance skI5 : MeasurableSpace M := borel M
private local instance skI6 : BorelSpace M := ⟨rfl⟩
variable [I.Boundaryless] [NeZero (Module.finrank ℝ E)]
/-- Ledger `Lem4.23` (label `none`, TeX line 1741). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel.exists_isHnCenter` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_23
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ r ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g r) x v v ≤ deriv (fun q => (g q).inner x v v) r)
    (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) (x : M) :
    ∃ z, IsHnCenter g K x t s z :=
  RicciFlow.Analysis.Heat.Evolving.IsEvolvingHeatKernel.exists_isHnCenter hK hg hSR has hst htb
    x
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Lem4.23 (proves)
--   from `RicciFlow.Bamler.Variance.Centers`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff ENNReal
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Variance
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance skI7 : MeasurableSpace M := borel M
private local instance skI8 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Lem4.23` (label `none`, TeX line 1741). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.IsHnCenter.dist_le` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_23_2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z w : M} (hz : IsHnCenter g K x t s z) (hw : IsHnCenter g K x t s w) :
    (riemannianEDistOf (g s) z w).toReal ≤ 2 * Real.sqrt (Hn (Module.finrank ℝ E) * (t-s)) :=
  RicciFlow.Analysis.Heat.Evolving.IsHnCenter.dist_le hK has htb hz hw
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Lem4.24 (proves)
--   from `RicciFlow.Bamler.Variance.CenterBallConcentration`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance skI9 : MeasurableSpace M := borel M
private local instance skI10 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Lem4.24` (label `Lem_mass_ball_Var`, TeX line 1746). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.IsHnCenter.one_sub_variance_div_le_ball_mass` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_24
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (htb : t ≤ b)
    {x z : M} (hz : IsHnCenter g K x t s z) (hr : 0 < r) :
    1 - Hn (Module.finrank ℝ E) * (t - s) / r ^ 2 ≤
      (conjugateKernelMeasure g K t x s).real (riemannianBallOf (g s) z r) :=
  RicciFlow.Analysis.Heat.Evolving.IsHnCenter.one_sub_variance_div_le_ball_mass hK has htb hz hr
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Prop4.25 (proves)
--   from `RicciFlow.Analysis.Heat.Evolving.ParabolicNeighborhood`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance skI11 : MeasurableSpace M := borel M
private local instance skI12 : BorelSpace M := ⟨rfl⟩
variable [I.Boundaryless]
/-- Ledger `Prop4.25` (label `Prop_basic_parab_nbhd`, TeX line 1787). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.kernelParabolicNeighborhood_mono` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_25
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x : M × ℝ)
    {A₁ A₂ Tm₁ Tm₂ Tp₁ Tp₂ : ℝ≥0} (hA : A₁ ≤ A₂) (hm : Tm₁ ≤ Tm₂) (hp : Tp₁ ≤ Tp₂)
    (hb₂ : a ≤ x.2 - Tm₂) :
    kernelParabolicNeighborhood hK x A₁ Tm₁ Tp₁ ⊆
      kernelParabolicNeighborhood hK x A₂ Tm₂ Tp₂ :=
  RicciFlow.Analysis.Heat.Evolving.kernelParabolicNeighborhood_mono hK hg hSR x hA hm hp hb₂
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Prop4.25 (proves)
--   from `RicciFlow.Analysis.Heat.Evolving.ParabolicBall`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
variable [I.Boundaryless]
/-- Ledger `Prop4.25` (label `Prop_basic_parab_nbhd`, TeX line 1787). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.kernelParabolicBall_subset_of_overlap` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_25_2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (p : M) (v : TangentSpace I p),
      -2 * ricciTensor (g t) p v v ≤ deriv (fun s => (g s).inner p v v) t)
    (x₁ x₂ : M × ℝ) (r₁ r₂ : ℝ≥0)
    (hb : a ≤ x₂.2 - ((2 * r₁ + r₂) ^ 2 : ℝ≥0))
    (hinter : (kernelParabolicBall hK x₁ r₁ ∩ kernelParabolicBall hK x₂ r₂).Nonempty) :
    kernelParabolicBall hK x₁ r₁ ⊆ kernelParabolicBall hK x₂ (2 * r₁ + r₂) :=
  RicciFlow.Analysis.Heat.Evolving.kernelParabolicBall_subset_of_overlap hK hg hSR x₁ x₂ r₁ r₂
    hb hinter
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Prop4.28 (proves)
--   from `RicciFlow.Bamler.Entropy.SmallTime`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI13 : MeasurableSpace M := borel M
private local instance skI14 : BorelSpace M := ⟨rfl⟩
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Ledger `Prop4.28` (label `Prop_NN_basic_properties`, TeX line 1851). Restates the type of
`RicciFlow.Bamler.Entropy.pointedNashEntropy_continuousOn_scale` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_28
    {g : ℝ → SmoothRiemannianMetric I M} {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (hTb : T ≤ b) (x : M) :
    ContinuousOn (fun τ => pointedNashEntropy g K (T - τ) T x)
      (Ioc 0 (T - a)) :=
  RicciFlow.Bamler.Entropy.pointedNashEntropy_continuousOn_scale hK hg hTb x
end RicciFlow.Bamler.Entropy
end
end

-- Prop4.28 (proves)
--   from `RicciFlow.Bamler.Entropy.PointedPerelman`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance skI15 : MeasurableSpace M := borel M
private local instance skI16 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.28` (label `Prop_NN_basic_properties`, TeX line 1851). Restates the type of
`RicciFlow.Bamler.Entropy.pointedNashEntropy_hasDerivAt_scale` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_28_2
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K) (hTb : T ≤ b)
    (htau : tau ∈ Ioo 0 (T - a)) (hTtau : T - tau ∈ D.regular) (x : M) :
    HasDerivAt (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
      (densityPerelmanEnergy (S.family.metric (T - tau)) tau
        (fun y => K x T y (T - tau)) - (Module.finrank ℝ E : ℝ) / (2 * tau)) tau :=
  RicciFlow.Bamler.Entropy.pointedNashEntropy_hasDerivAt_scale S hS hK hTb htau hTtau x
end RicciFlow.Bamler.Entropy
end
end

-- Prop4.28 (proves)
--   from `RicciFlow.Bamler.Entropy.PointedPerelmanEndpoints`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
namespace RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance skI17 : MeasurableSpace M := borel M
private local instance skI18 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.28` (label `Prop_NN_basic_properties`, TeX line 1851). Restates the type of
`RicciFlow.Bamler.Entropy.scale_pointedNashEntropy_second_hasDerivWithinAt` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_28_3
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T tau : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (htau : tau ∈ Ioc 0 (T - a)) (x : M) :
    let g := S.family.metric (T - tau)
    let f := perelmanPotential (Module.finrank ℝ E) tau (fun y => K x T y (T - tau))
    let hf := perelmanPotential_contMDiff (Module.finrank ℝ E) htau.1
      ((hK.smooth.contMDiff_spatial (by linarith [htau.2])
        (by linarith [htau.1]) hTb).comp (contMDiff_const.prodMk contMDiff_id))
      (hK.positive (T - tau) T (by linarith [htau.2]) (by linarith [htau.1]) hTb x)
    HasDerivWithinAt (fun r => derivWithin
      (fun q => q * pointedNashEntropy S.family.metric K (T - q) T x) (Ioc 0 (T - a)) r)
      (-2 * tau * (∫ y, K x T y (T - tau) * normSq0S g y 2
        (metricRicciAt g y + hessianSec (metricCov g) (metricCov_smooth g) f hf y -
          (1 / (2 * tau)) • metricTensor0S g y)
        ∂riemannianVolumeMeasure (I := I) (M := M) g)) (Ioc 0 (T - a)) tau :=
  RicciFlow.Bamler.Entropy.scale_pointedNashEntropy_second_hasDerivWithinAt S hS hK hg hTb hflow
    hcarrier htau x
end RicciFlow.Bamler.Entropy
end
end

-- Prop4.28 (proves)
--   from `RicciFlow.Bamler.Entropy.Signs`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI19 : MeasurableSpace M := borel M
private local instance skI20 : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
include hS hK hg hTb hflow hcarrier
/-- Ledger `Prop4.28` (label `Prop_NN_basic_properties`, TeX line 1851). Restates the type of
`RicciFlow.Bamler.Entropy.pointedNashEntropy_deriv_nonpos` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_28_4
    {τ : ℝ}
    (hτ : τ ∈ Ioo 0 (T - a)) (x : M) :
    deriv (fun r => pointedNashEntropy S.family.metric K (T - r) T x) τ ≤ 0 :=
  RicciFlow.Bamler.Entropy.pointedNashEntropy_deriv_nonpos S hS hK hg hTb hflow hcarrier hτ x
end RicciFlow.Bamler.Entropy
end
end

-- Prop4.28 (proves)
--   from `RicciFlow.Bamler.Entropy.Signs`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI21 : MeasurableSpace M := borel M
private local instance skI22 : BorelSpace M := ⟨rfl⟩
variable {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
  (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
  (hK : IsEvolvingHeatKernel S.family.metric a b K)
  (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
  (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
include hS hK hg hTb hflow hcarrier
omit [NeZero (Module.finrank ℝ E)] in
/-- Ledger `Prop4.28` (label `Prop_NN_basic_properties`, TeX line 1851). Restates the type of
`RicciFlow.Bamler.Entropy.le_pointedNashEntropy_derivWithin` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_28_5
    {τ Rmin : ℝ}
    (hτ : τ ∈ Ioc 0 (T - a)) (x : M)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric (T - τ)) y) :
    Rmin - (Module.finrank ℝ E : ℝ) / (2 * τ) ≤
      derivWithin (fun r => pointedNashEntropy S.family.metric K (T - r) T x)
        (Ioc 0 (T - a)) τ :=
  RicciFlow.Bamler.Entropy.le_pointedNashEntropy_derivWithin S hS hK hg hTb hflow hcarrier hτ x
    hR
end RicciFlow.Bamler.Entropy
end
end

-- Prop4.28 (proves)
--   from `RicciFlow.Bamler.Entropy.NashDoubling`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance skI23 : MeasurableSpace M := borel M
private local instance skI24 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.28` (label `Prop_NN_basic_properties`, TeX line 1851). Restates the type of
`RicciFlow.Bamler.Entropy.pointedNashEntropy_antitoneOn_scale` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_28_6
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b T : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ D.regular) (hcarrier : Icc a T ⊆ D.carrier)
    (hn : 0 < Module.finrank ℝ E) (x : M) :
    AntitoneOn (fun τ => pointedNashEntropy S.family.metric K (T - τ) T x)
      (Ioc 0 (T - a)) :=
  RicciFlow.Bamler.Entropy.pointedNashEntropy_antitoneOn_scale S hS hK hg hTb hflow hcarrier hn
    x
end RicciFlow.Bamler.Entropy
end
end

-- Lem4.36 (proves)
--   from `RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
section Flow
variable [I.Boundaryless] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
private local instance skI25 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
/-- Ledger `Lem4.36` (label `Lem_lower_scal`, TeX line 1889). Restates the type of
`DifferentialGeometry.PDE.RicciFlow.scalar_lower_bound_slab` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_36
    [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b c : ℝ} (hslab : Icc a b ⊆ D.carrier) (hregular : Ioo a b ⊆ D.regular)
    (hinit : ∀ x, c ≤ S.scalar a x) :
    ∀ t ∈ Icc a b,
      0 < 1 - (2 / (Module.finrank ℝ E : ℝ)) * c * (t-a) ∧
      ∀ x, c/(1 - (2 / (Module.finrank ℝ E : ℝ)) * c * (t-a)) ≤ S.scalar t x :=
  DifferentialGeometry.PDE.RicciFlow.scalar_lower_bound_slab S hS hslab hregular hinit
end Flow
end DifferentialGeometry.PDE.RicciFlow
end
end

-- Lem4.36 (proves)
--   from `RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
section Flow
variable [I.Boundaryless] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
private local instance skI26 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
/-- Ledger `Lem4.36` (label `Lem_lower_scal`, TeX line 1889). Restates the type of
`DifferentialGeometry.PDE.RicciFlow.scalar_lower_bound_from_finite_past` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_36_2
    [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {α t : ℝ} (hαt : α < t) (hslab : Ioc α t ⊆ D.carrier)
    (hregular : Ioo α t ⊆ D.regular) (x : M) :
    -(Module.finrank ℝ E : ℝ)/(2*(t-α)) ≤ S.scalar t x :=
  DifferentialGeometry.PDE.RicciFlow.scalar_lower_bound_from_finite_past S hS hαt hslab hregular
    x
end Flow
end DifferentialGeometry.PDE.RicciFlow
end
end

-- Lem4.36 (proves)
--   from `RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.Parabolic
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
section Flow
variable [I.Boundaryless] [CompactSpace M]
  [NeZero (Module.finrank ℝ E)]
private local instance skI27 : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by decide)
/-- Ledger `Lem4.36` (label `Lem_lower_scal`, TeX line 1889). Restates the type of
`DifferentialGeometry.PDE.RicciFlow.scalar_nonneg_of_ancient` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem4_36_3
    [Nonempty M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {t : ℝ} (hslab : Iic t ⊆ D.carrier) (hregular : Iio t ⊆ D.regular) (x : M) :
    0 ≤ S.scalar t x :=
  DifferentialGeometry.PDE.RicciFlow.scalar_nonneg_of_ancient S hS hslab hregular x
end Flow
end DifferentialGeometry.PDE.RicciFlow
end
end

-- Prop4.46 (proves)
--   from `RicciFlow.Analysis.Heat.Evolving.L1Poincare`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal
open Manifold ProbabilityTheory
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance skI28 : MeasurableSpace M := borel M
private local instance skI29 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.46` (label `Prop_Poincare`, TeX line 1966). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.integral_abs_sub_integral_conjugateKernel_le_gradient` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_46
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) :
    (∫ y, |h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s|
      ∂conjugateKernelMeasure g K t x s) ≤ Real.sqrt (Real.pi * (t-s)) *
        ∫ y, Real.sqrt ((g s).inner y (gradientFun (g s) h y) (gradientFun (g s) h y))
          ∂conjugateKernelMeasure g K t x s :=
  RicciFlow.Analysis.Heat.Evolving.integral_abs_sub_integral_conjugateKernel_le_gradient hK hg
    has hst htb hh hSR x
end
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Prop4.46 (proves)
--   from `RicciFlow.Analysis.Heat.Evolving.Poincare`
section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance skI30 : MeasurableSpace M := borel M
private local instance skI31 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.46` (label `Prop_Poincare`, TeX line 1966). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.kernelEvolution_two_poincare` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_46_2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hSR : ∀ q ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g q) y V V ≤ deriv (fun u => (g u).inner y V V) q)
    (x : M) :
    (2 * (t-s) * (g t).inner x (gradientFun (g t) (kernelEvolution g K s φ t) x)
      (gradientFun (g t) (kernelEvolution g K s φ t) x) ≤
        ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s)) ∧
    (ProbabilityTheory.variance φ (conjugateKernelMeasure g K t x s) ≤
      2 * (t-s) * ∫ y, (g s).inner y (gradientFun (g s) φ y)
        (gradientFun (g s) φ y) ∂conjugateKernelMeasure g K t x s) :=
  RicciFlow.Analysis.Heat.Evolving.kernelEvolution_two_poincare hK hg has hst htb φ hφ hSR x
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Prop4.46 (proves)
--   from `RicciFlow.Analysis.Heat.Evolving.LpPoincareAboveTwo`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold ProbabilityTheory
open scoped Topology ENNReal NNReal ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving
namespace RicciFlow.Analysis.Heat.Evolving
section
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M]
private local instance skI32 : MeasurableSpace M := borel M
private local instance skI33 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.46` (label `Prop_Poincare`, TeX line 1966). Restates the type of
`RicciFlow.Analysis.Heat.Evolving.kernel_lp_poincare_ge_two` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_46_3
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (hg : MetricFamilyLocallySmoothOn g a b)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (h : M → ℝ) (hh : ContMDiff I 𝓘(ℝ) 1 h)
    (hSR : ∀ r ∈ Ioo s t, ∀ (y : M) (V : TangentSpace I y),
      -2 * ricciTensor (g r) y V V ≤ deriv (fun q => (g q).inner y V V) r)
    (x : M) {p : ℝ} (hp : 2 ≤ p) :
    lpNorm (fun y => h y - ∫ z, h z ∂conjugateKernelMeasure g K t x s)
        (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) ≤
      Real.sqrt (2 * (p - 1)) * Real.sqrt (t - s) *
        lpNorm (fun y => Real.sqrt ((g s).inner y (gradientFun (g s) h y)
          (gradientFun (g s) h y))) (ENNReal.ofReal p) (conjugateKernelMeasure g K t x s) :=
  RicciFlow.Analysis.Heat.Evolving.kernel_lp_poincare_ge_two hK hg has hst htb h hh hSR x hp
end
end RicciFlow.Analysis.Heat.Evolving
end
end

-- Prop4.47 (proves)
--   from `RicciFlow.Bamler.Entropy.NashUniform`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
/-- Ledger `Prop4.47` (label `Prop_L_infty_HK_bound`, TeX line 1981). Restates the type of
`RicciFlow.Bamler.Entropy.kernel_le_entropy_normalized_of_scalar_lower_slab` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_47
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ q ∈ Icc s t, ∀ y, Rmin ≤ metricScalarAt (S.family.metric q) y)
    (x w : M) :
    K x t w s ≤
      kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (t - s))) /
        (t - s) ^ ((Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-pointedNashEntropy S.family.metric K s t x) :=
  RicciFlow.Bamler.Entropy.kernel_le_entropy_normalized_of_scalar_lower_slab S hS hK hg hflow
    hcarrier has hst htb hn Rmin hR x w
end RicciFlow.Bamler.Entropy
end
end

-- Lem5.9 (proves)
--   from `RicciFlow.Bamler.Structure.Splitting`
section
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI34 : MeasurableSpace M := borel M
private local instance skI35 : BorelSpace M := ⟨rfl⟩
variable [I.Boundaryless]
/-- Ledger `Lem5.9` (label `Lem_prop_3_strong_splitting`, TeX line 2075). Restates the type of
`RicciFlow.Bamler.Structure.exists_strongSplittingMap_sub_const` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem5_9
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    (y : Fin k → ℝ → M → ℝ)
    (hy : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry (y i))
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
      HasDerivWithinAt (fun s ↦ y i s x) (sliceLaplacian g t (y i t) x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t)
    (hgram : ∀ i j, splittingGramError g K T ε r p y i j ≤ ENNReal.ofReal ε) :
    ∃ v : Fin k → ℝ, IsStrongSplittingMap g K T ε r p (fun i t x ↦ y i t x - v i) :=
  RicciFlow.Bamler.Structure.exists_strongSplittingMap_sub_const hK has hTb hε₀ hε₁ hr p y hy
    hheat hgram
end RicciFlow.Bamler.Structure
end
end

-- Lem5.9 (proves)
--   from `RicciFlow.Bamler.Structure.Splitting`
section
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI36 : MeasurableSpace M := borel M
private local instance skI37 : BorelSpace M := ⟨rfl⟩
variable [I.Boundaryless]
/-- Ledger `Lem5.9` (label `Lem_prop_3_strong_splitting`, TeX line 2075). Restates the type of
`RicciFlow.Bamler.Structure.splitting_normalizing_vector_eq_pole_value` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem5_9_2
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M) {k : ℕ}
    {y y' : Fin k → ℝ → M → ℝ} {v : Fin k → ℝ}
    (hstrong : IsStrongSplittingMap g K T ε r p (fun i t x ↦ y i t x - v i))
    (hext : ∀ i, IsHeatSolution g (splittingStart T ε r) T
      (y' i (splittingStart T ε r)) (y' i))
    (heq : ∀ i t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
      ∀ x, y i t x = y' i t x) : v = fun i ↦ y' i T p :=
  RicciFlow.Bamler.Structure.splitting_normalizing_vector_eq_pole_value hK has hTb hε₀ hε₁ hr p
    hstrong hext heq
end RicciFlow.Bamler.Structure
end
end

-- Lem5.9 (proves)
--   from `RicciFlow.Bamler.Structure.Splitting`
section
noncomputable section
open Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI38 : MeasurableSpace M := borel M
private local instance skI39 : BorelSpace M := ⟨rfl⟩
variable [I.Boundaryless]
/-- Ledger `Lem5.9` (label `Lem_prop_3_strong_splitting`, TeX line 2075). Restates the type of
`RicciFlow.Bamler.Structure.splitting_mean_eq_zero_of_eq_zero_at` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem5_9_3
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b T ε r : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ splittingStart T ε r) (hTb : T ≤ b)
    (hε₀ : 0 < ε) (hε₁ : ε < 1) (hr : 0 < r) (p : M)
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u)
      (Icc (splittingStart T ε r) (splittingEnd T ε r) ×ˢ univ))
    (hheat : ∀ t, t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) → ∀ x,
      HasDerivWithinAt (fun s ↦ u s x) (sliceLaplacian g t (u t) x)
        (Icc (splittingStart T ε r) (splittingEnd T ε r)) t)
    {t t' : ℝ} (ht : t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht' : t' ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (hzero : (∫ x, u t' x ∂conjugateKernelMeasure g K T p t') = 0) :
    (∫ x, u t x ∂conjugateKernelMeasure g K T p t) = 0 :=
  RicciFlow.Bamler.Structure.splitting_mean_eq_zero_of_eq_zero_at hK has hTb hε₀ hε₁ hr p hu
    hheat ht ht' hzero
end RicciFlow.Bamler.Structure
end
end

-- Prop6.5 (proves)
--   from `RicciFlow.Bamler.Structure.ExponentialPotential`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI40 : MeasurableSpace M := borel M
private local instance skI41 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop6.5` (label `Prop_int_ealphaf`, TeX line 2192). Restates the type of
`RicciFlow.Bamler.Structure.integral_exp_kernelPotential_le` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop6_5
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b s T α Rmin : ℝ} (hflow : Ioo a T ⊆ J.regular)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, Real.exp (α * kernelPotential S.base.metric K s T p x)
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) :=
  RicciFlow.Bamler.Structure.integral_exp_kernelPotential_le S hS hflow hg hK has hsT hTb p hα
    hR
end RicciFlow.Bamler.Structure
end
end

-- Prop7.1 (proves)
--   from `RicciFlow.Bamler.Structure.SelfsimilarForward`
section
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
/-- Ledger `Prop7.1` (label `Prop_NN_almost_constant_selfsimilar`, TeX line 2337). Restates the
type of `RicciFlow.Bamler.Structure.isAlmostSelfsimilar_of_nash_drop` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_1
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T δ ε r Y : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hdrop : pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p) :
    IsAlmostSelfsimilar S K T ε r p :=
  RicciFlow.Bamler.Structure.isAlmostSelfsimilar_of_nash_drop S hS hK hg hTb hflow hcarrier ha
    hδ hε hr hsmall p hanchor hdrop
end RicciFlow.Bamler.Structure
end
end

-- Prop7.9 (proves)
--   from `RicciFlow.Bamler.Structure.AlmostScalarMonotonicity`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance skI42 : MeasurableSpace M := borel M
private local instance skI43 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop7.9` (label `Prop_scalar curvature_almost_ss`, TeX line 2379). Restates the type
of `RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_9
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r Y t₁ t₂ : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε)
    (hsmall : δ ≤ scalarAlmostMonotonicityThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) + ε :=
  RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon h hS hK hg
    ha hTb hflow hcarrier hε hsmall hanchor ht₁ ht₂ horder
end RicciFlow.Bamler.Structure
end
end

-- Prop9.1 (proves)
--   from `RicciFlow.Bamler.Structure.DistanceExpansion`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance skI44 : MeasurableSpace M := borel M
private local instance skI45 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop9.1` (label `Prop_dist_expansion_almost_ss`, TeX line 2736). Restates the type of
`RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.wassersteinOne_le` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop9_1
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T T₁ δ r Y D β w v : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (h₁b : T₁ ≤ b)
    (hβ : 0 < β)
    (hsmall : δ ≤ distanceExpansionThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    let hδβ := hsmall.trans
      (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hw
    let hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ ha hsep hv
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2.le h₁b q)).toReal ≤ D * r →
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hK hv'.1 hv'.2.1.le hTb p)
      (conjugateKernelProbability S.base.metric K hK hv'.1 hv'.2.2.le h₁b q)).toReal ≤
      distanceExpansionBound (Module.finrank ℝ E) Y D β * r :=
  RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.wassersteinOne_le h hS hK hg hflow hcarrier ha
    hTb h₁b hβ hsmall hanchor hsep hw hv q
end RicciFlow.Bamler.Structure
end
end

-- Prop10.1 (proves)
--   from `RicciFlow.Bamler.Structure.TwoPoleAlmostStatic`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance skI46 : MeasurableSpace M := borel M
private local instance skI47 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop10.1` (label `Prop_almost_static`, TeX line 2919). Restates the type of
`RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.isAlmostStatic_unit_of_two_poles` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop10_1
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ ε Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ 1 p) (hsecond : IsAlmostSelfsimilar S K U δ 1 q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ 1) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsep : β ≤ U - T) (hgap : U - T ≤ β⁻¹)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - 1) T p)
    (hw : w ∈ Icc (T - β⁻¹) T) :
    let horder : T ≤ U := sub_nonneg.mp (hβ.le.trans hsep)
    let hδβ := (hsmall.trans
      (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
        (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by
        simp only [one_pow, mul_one, abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith only [hgap])
      (by simpa only [min_eq_left horder, one_pow, mul_one] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D →
    IsAlmostStatic S K T ε 1 p :=
  RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.isAlmostStatic_unit_of_two_poles h hsecond hS
    hK hg hflow hcarrier ha hTb hUb hβ hε hsep hgap hsmall hanchor hw
end RicciFlow.Bamler.Structure
end
end

-- Prop10.8 (proves)
--   from `RicciFlow.Bamler.Structure.CommonAlmostEuclideanSplitting`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance skI48 : MeasurableSpace M := borel M
private local instance skI49 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop10.8` (label `Prop_almost_split_Rk`, TeX line 2992). Restates the type of
`RicciFlow.Bamler.Structure.exists_weakSplittingMap_of_common_transport_poles` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop10_8
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y D ε ℓ D₀ w : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ 1 (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ 1) (hUb : ∀ i, U i ≤ b)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hgap : ∀ i, U i - U i₀ ≤ potentialSeparationPoleGap (Module.finrank ℝ E) * ℓ ^ 2)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hcard : potentialCommonSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialCommonSplittingSelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - 1) (U i) (p i))
    (hw : w ∈ Icc (U i₀ - 2) (U i₀)) :
    let hav : a ≤ U i₀ - 10 := by
      have hδsep : δ ≤ potentialSeparationCommonThreshold
          (Module.finrank ℝ E) Y D (1 / 2) (ℓ ^ 2) :=
        ((hsmall.trans (min_le_right _ _)).trans (min_le_right _ _)).trans (min_le_left _ _)
      have hδ10 : δ ≤ 1 / 10 := ((hδsep.trans (min_le_left _ _)).trans
        (min_le_right _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hh : a ≤ U i₀ - δ⁻¹ := by
        simpa only [splittingStart, one_pow, mul_one] using ha
      linarith only [hh, hinv]
    let haw : a ≤ w := hav.trans (by linarith only [hw.1])
    (∀ i, (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK haw hw.2 (hUb i₀) (p i₀))
      (conjugateKernelProbability S.base.metric K hK haw (hw.2.trans (horder i))
        (hUb i) (p i))).toReal ≤ D) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      exact hav.trans (by linarith only [hh])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 ≤ U i₀ := by nlinarith only [sq_nonneg ℓ]
    Pairwise (fun i j => D₀ * ℓ ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder i)) (hUb i) (p i))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder j)) (hUb j) (p j))).toReal) →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε 1 (p i₀) y :=
  RicciFlow.Bamler.Structure.exists_weakSplittingMap_of_common_transport_poles U p i₀ k h hS hK
    hg hflow hcarrier ha hUb hε hℓ hk horder hgap hDsep hcard hsmall hanchor hw
end RicciFlow.Bamler.Structure
end
end

-- Lem10.10 (proves)
--   from `RicciFlow.Bamler.Structure.GradientAlmostConstantContinuousConstruction`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance skI50 : MeasurableSpace M := borel M
private local instance skI51 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Lem10.10` (label `Lem_nabu_almost_constant`, TeX line 3026). Restates the type of
`RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.gradient_almost_constant` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem10_10
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r s d Y A δstar : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : 0 < ε) (hδstar : 0 < δstar)
    (hsmall : δ ≤ continuousGradientAlmostConstantThreshold (Module.finrank ℝ E) Y ε A δstar)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (hsd : s ≤ d)
    (hband : Icc s d ⊆ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (u : ℝ → M → ℝ)
    (hu : ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry u) (Icc s d ×ˢ univ))
    (hδ : (∫ t in s..d, ∫ x,
      (Real.sqrt (T - t))⁻¹ * |deriv (fun r => u r x) t| +
      normSq0S (S.family.metric t) x 2 (hessTensorAt (S.family.metric t) (u t) x)
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ δ)
    (hA : (∫ t in s..d, ∫ x,
      (T - t)⁻¹ ^ 5 * u t x ^ 8 +
      (T - t)⁻¹ * (normGradSqFun (S.family.metric t) (u t) x) ^ 2 +
      deriv (fun r => u r x) t ^ 2
      ∂conjugateKernelMeasure S.family.metric K T p t) ≤ A) :
    ∃ q₀ : ℝ,
      IntegrableOn (fun t => ∫ x, (T - t)⁻¹ *
        |normGradSqFun (S.family.metric t) (u t) x - q₀|
        ∂conjugateKernelMeasure S.family.metric K T p t) (Icc s d) ∧
      (∫ t in s..d, ∫ x, (T - t)⁻¹ *
        |normGradSqFun (S.family.metric t) (u t) x - q₀|
        ∂conjugateKernelMeasure S.family.metric K T p t) ≤
        δstar :=
  RicciFlow.Bamler.Structure.IsAlmostSelfsimilar.gradient_almost_constant h hS hK hg ha hTb
    hflow hcarrier hε hδstar hsmall hanchor hsd hband u hu hδ hA
end RicciFlow.Bamler.Structure
end
end

-- Lem10.23 (proves)
--   from `RicciFlow.Analysis.InnerProductSpace.BoundedOrthonormalFamily`
section
set_option autoImplicit false
noncomputable section
open scoped BigOperators
namespace InnerProductSpace
/-- Ledger `Lem10.23` (label `Lem_Eucl_vs_covering`, TeX line 3129). Restates the type of
`InnerProductSpace.exists_orthonormal_combinations_of_card_ge` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem10_23
    {V ι : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype ι]
    {v : ι → V} {A ℓ : ℝ} (k : ℕ)
    (hA : 0 < A) (hℓ : 0 < ℓ) (hℓ1 : ℓ ≤ 1) (hv : ∀ i, ‖v i‖ ≤ A)
    (hsep : Pairwise (fun i j => ℓ ≤ dist (v i) (v j)))
    (hcard : 2 * (16 * A + 1) ^ k * (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ)) :
    ∃ a : Fin (k + 1) → ι → ℝ,
      Orthonormal ℝ (fun l => ∑ i, a l i • v i) ∧
      ∀ l i, |a l i| ≤ orthonormalCoefficientBound A ℓ (k + 1) :=
  InnerProductSpace.exists_orthonormal_combinations_of_card_ge k hA hℓ hℓ1 hv hsep hcard
end InnerProductSpace
end
end

-- Prop11.2 (proves)
--   from `RicciFlow.Bamler.Structure.ScaleNormalizedStratificationCover`
section
set_option autoImplicit false
noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open scoped Manifold ContDiff NNReal ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
/-- Ledger `Prop11.2` (label `Prop_Quantitative_Strat_preliminary`, TeX line 3404). Restates the
type of `RicciFlow.Bamler.Structure.exists_finset_scaleNormalized_stratum_cover` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop11_2
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b Y ε : ℝ} (k : ℕ) (o : M × ℝ) (R τ : ℝ≥0) (hR : 0 < (R : ℝ))
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hτ : (τ : ℝ) ∈ Ioo (0 : ℝ) ε)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (Q : Set (M × ℝ))
    (hQ : Q ⊆ scaleNormalizedWeakQuantitativeStratum S K ε k
      ((τ : ℝ) * R) (ENNReal.ofReal (ε * R)) ∩ kernelParabolicBall hK o R)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (o.2 - (R : ℝ) ^ 2) o.2 o.1)
    (hao : a ≤ o.2 - 2 * (R : ℝ) ^ 2) :
    ∃ u : Finset (M × ℝ), (u : Set (M × ℝ)) ⊆ Q ∧
      (u.card : ℝ) ≤ scaleNormalizedStratificationCoverConstant (Module.finrank ℝ E) Y ε *
        (τ : ℝ) ^ (-(k : ℝ) - ε) ∧
      Q ⊆ ⋃ z ∈ u, kernelParabolicBall hK z (τ * R) :=
  RicciFlow.Bamler.Structure.exists_finset_scaleNormalized_stratum_cover k o R τ hR hε hτ hS hK
    hg hflow hcarrier Q hQ hN hao
end RicciFlow.Bamler.Structure
end
end

-- Lem11.3 (proves)
--   from `RicciFlow.Bamler.Structure.ParabolicPreparationCover`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
/-- Ledger `Lem11.3` (label `Lem_quant_strat_preparation`, TeX line 3419). Restates the type of
`RicciFlow.Bamler.Structure.exists_finset_parabolic_preparation_cover` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem11_3
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (k : ℕ) (o : M × ℝ)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ z ∈ kernelParabolicBall hK o 1,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - 1) z.2 z.1)
    (ha : ∀ z ∈ splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1,
      a ≤ splittingStart z.2 δ 1) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩
    ∃ u : Finset (M × ℝ),
      (u : Set (M × ℝ)) ⊆ splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1 ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧
      splittingPreparationSet S K δ ε 1 k ∩ kernelParabolicBall hK o 1 ⊆
        ⋃ x ∈ u, kernelParabolicBall hK x R :=
  RicciFlow.Bamler.Structure.exists_finset_parabolic_preparation_cover k o hS hK hg hflow
    hcarrier hε hσ hsmall hanchor ha
end RicciFlow.Bamler.Structure
end
end

-- Lem11.3 (proves)
--   from `RicciFlow.Bamler.Structure.ScaleNormalizedPreparationCover`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Analysis.Parabolic RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]
/-- Ledger `Lem11.3` (label `Lem_quant_strat_preparation`, TeX line 3419). Restates the type of
`RicciFlow.Bamler.Structure.exists_finset_scaleNormalized_preparation_cover` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem11_3_2
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ Y ε σ : ℝ} (k : ℕ) (o : M × ℝ) (r : ℝ≥0) (hr : 0 < (r : ℝ))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hσ : σ ∈ Ioc (0 : ℝ) 1)
    (hsmall : δ ≤ parabolicPreparationSelfsimilarThreshold (Module.finrank ℝ E) Y ε σ)
    (hanchor : ∀ z ∈ kernelParabolicBall hK o r,
      -Y ≤ pointedNashEntropy S.base.metric K (z.2 - (r : ℝ) ^ 2) z.2 z.1)
    (ha : ∀ z ∈ scaleNormalizedSplittingPreparationSet S K δ ε r k ∩
      kernelParabolicBall hK o r, a ≤ splittingStart z.2 δ r) :
    let R : ℝ≥0 := ⟨σ, hσ.1.le⟩ * r
    ∃ u : Finset (M × ℝ),
      (u : Set (M × ℝ)) ⊆ scaleNormalizedSplittingPreparationSet S K δ ε r k ∩
        kernelParabolicBall hK o r ∧
      (u.card : ℝ) ≤ parabolicPreparationCardinalityThreshold (Module.finrank ℝ E) Y *
        (σ⁻¹) ^ k ∧
      scaleNormalizedSplittingPreparationSet S K δ ε r k ∩ kernelParabolicBall hK o r ⊆
        ⋃ x ∈ u, kernelParabolicBall hK x R :=
  RicciFlow.Bamler.Structure.exists_finset_scaleNormalized_preparation_cover k o r hr hS hK hg
    hflow hcarrier hε hσ hsmall hanchor ha
end RicciFlow.Bamler.Structure
end
end

-- Prop14.1 (proves)
--   from `RicciFlow.Bamler.Structure.CanonicalStrongSplittingRegularity`
section
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure
/-- Ledger `Prop14.1` (label `Prop_eps_regularity_np2`, TeX line 4306). Restates the type of
`RicciFlow.Bamler.Structure.exists_canonical_strongSplitting_curvature_scale` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop14_1
    (n : ℕ) (Y : ℝ) :
    ∃ σ : ℝ, 0 < σ ∧ σ ≤ 1 ∧
      ∀ (M : Type u) [TopologicalSpace M]
        [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ M]
        [T2Space M] [CompactSpace M]
        (D : RealTimeInterval)
        (S : SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M) D),
        OrdConnected D.carrier → interior D.carrier ⊆ D.regular →
        RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier →
        ∀ K : KernelFunction M, IsEvolvingHeatKernelOn S.base.metric D.carrier K →
        ∀ (p : M) (T δ r : ℝ),
          IsAlmostStatic S K T δ r p → IsStronglySplit S.base.metric K T δ r p (n : ℤ) →
          δ ≤ σ → -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p →
          ENNReal.ofReal (δ * r) ≤ curvatureRadius S p T :=
  RicciFlow.Bamler.Structure.exists_canonical_strongSplitting_curvature_scale n Y
end RicciFlow.Bamler.Structure
end
end

-- Lem14.2 (proves)
--   from `RicciFlow.Bamler.Structure.EntropyRigidityScaleOne`
section
set_option autoImplicit false
noncomputable section
open Set Filter Manifold MeasureTheory DifferentialGeometry
  DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
  DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.Measure
  DifferentialGeometry.PDE.RicciFlow.Entropy
open scoped Manifold ContDiff BigOperators ENNReal Topology
namespace RicciFlow.Bamler.Structure
private local instance skI52 {X : Type*} [TopologicalSpace X] : MeasurableSpace X := borel X
private local instance skI53 {X : Type*} [TopologicalSpace X] : BorelSpace X := ⟨rfl⟩
universe u v w
/-- Ledger `Lem14.2` (label `Lem_lower_bound_WW`, TeX line 4330). Restates the type of
`RicciFlow.Bamler.Structure.exists_pos_entropyRigidity_scale_one` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem14_2
    (n : ℕ) (A : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (E : Type u) (H : Type v) (M : Type w)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [CompactSpace M] [I.Boundaryless], Module.finrank ℝ E = n →
      ∀ (g : SmoothRiemannianMetric I M) (f : M → ℝ), ContMDiff I 𝓘(ℝ) ∞ f →
      ∀ (y : Fin (Module.finrank ℝ E) → M → ℝ), (∀ i, ContMDiff I 𝓘(ℝ) ∞ (y i)) →
      ∀ W : ℝ,
      let μ := riemannianVolumeMeasure I M g
      let ν := perelmanWeightedMeasure μ (Module.finrank ℝ E) 1 f
      IsProbabilityMeasure ν → (∀ q, -A ≤ f q) →
      (∀ i, (∫ q, y i q ^ 2 ∂ν) ≤ A) →
      (∫ q, normGradSqFun g f q ∂ν) ≤ A →
      (∫ q, (∑ i, Real.sqrt (normSq0S g q 2 (hessTensorAt g (y i) q))) +
        (∑ i, ∑ j, |g.inner q (gradientFun g (y i) q) (gradientFun g (y j) q) -
          (if i = j then 1 else 0)|) + |f q - (∑ i, y i q ^ 2) / 4 - W| ∂ν) ≤ δ →
      -ε ≤ W :=
  RicciFlow.Bamler.Structure.exists_pos_entropyRigidity_scale_one n A hε
end RicciFlow.Bamler.Structure
end
end

-- Lem15.7 (proves)
--   from `RicciFlow.Bamler.Structure.CanonicalSplittingRegularity`
section
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Regularity
open scoped Manifold ContDiff ENNReal
universe u
namespace RicciFlow.Bamler.Structure
/-- Ledger `Lem15.7` (label `none`, TeX line 4594). Restates the type of
`RicciFlow.Bamler.Structure.canonicalSplittingRegularity_one` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_7
    (n : ℕ) : SK.Aspt15_6.{u} n 1 :=
  RicciFlow.Bamler.Structure.canonicalSplittingRegularity_one n
end RicciFlow.Bamler.Structure
end
end

-- Lem15.8 (proves)
--   from `RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}
/-- Ledger `Lem15.8` (label `Lem_conv_P_star`, TeX line 4610). Restates the type of
`mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem` (namespace
`Bamler.MetricFlow.Correspondence`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_8
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ ≤ p₁)
    (hbase : ((x none).time : ℝ) - m₁ ∈ I none)
    (hmem : ∃ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₀ ∈ I (some n),
        y (some n) ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₀ m₀ p₀ hb) :
    y none ∈ (F none).parabolicNeighborhood (x none) A₁ m₁ p₁ hbase :=
  mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem hC hTimes x y hx hy hA hm hp
    hbase hmem
end Bamler.MetricFlow.Correspondence
end
end

-- Lem15.8 (proves)
--   from `RicciFlow.Bamler.MetricFlow.PointConvergenceNeighborhood`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}
/-- Ledger `Lem15.8` (label `Lem_conv_P_star`, TeX line 4610). Restates the type of
`Bamler.MetricFlow.Correspondence.eventually_mem_parabolicNeighborhood_of_pointConverges` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_8_2
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (x y : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ I (some n))
    (hmem : y none ∈ (F none).parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
        y (some n) ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb :=
  Bamler.MetricFlow.Correspondence.eventually_mem_parabolicNeighborhood_of_pointConverges hC
    hTimes x y hx hy hA hm hp hbase₀ hbase₁ hsourceBase hmem
end Bamler.MetricFlow.Correspondence
end
end

-- Lem15.8 (proves)
--   from `RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}
/-- Ledger `Lem15.8` (label `Lem_conv_P_star`, TeX line 4610). Restates the type of
`RicciFlow.Bamler.Structure.mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_8_3
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (x y : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ ≤ p₁)
    (hbase : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hmem : ∃ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₀ ∈ (P (some n)).times,
        y (some n) ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₀ m₀ p₀ hb) :
    y none ∈ (P none).flow.parabolicNeighborhood (x none) A₁ m₁ p₁ hbase :=
  RicciFlow.Bamler.Structure.mem_parabolicNeighborhood_of_pointConverges_of_frequently_mem hconv
    hTimes x y hx hy hA hm hp hbase hmem
end RicciFlow.Bamler.Structure
end
end

-- Lem15.8 (proves)
--   from `RicciFlow.Bamler.Structure.ParabolicNeighborhoodConvergence`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory MeasureTheory.ProbabilityMeasure
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped ENNReal NNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}
/-- Ledger `Lem15.8` (label `Lem_conv_P_star`, TeX line 4610). Restates the type of
`RicciFlow.Bamler.Structure.eventually_mem_parabolicNeighborhood_of_pointConverges` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_8_4
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (x y : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hy : C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅)
    {A₀ A₁ m₀ m₁ p₀ p₁ : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hp : p₀ < p₁)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hsourceBase : ∀ᶠ n in atTop,
      ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times)
    (hmem : y none ∈ (P none).flow.parabolicNeighborhood (x none) A₀ m₀ p₀ hbase₀) :
    ∀ᶠ n in atTop,
      ∃ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
        y (some n) ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ p₁ hb :=
  RicciFlow.Bamler.Structure.eventually_mem_parabolicNeighborhood_of_pointConverges hconv hTimes
    x y hx hy hA hm hp hbase₀ hbase₁ hsourceBase hmem
end RicciFlow.Bamler.Structure
end
end

-- Lem15.10 (proves)
--   from `RicciFlow.Bamler.Structure.AllCenterLimitParabolicMass`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)] [∀ k, ChartedSpace H (M k)]
  [∀ k, IsManifold I ∞ (M k)] [∀ k, T2Space (M k)] [∀ k, CompactSpace (M k)]
private local instance skI54 (k : ℕ) : MeasurableSpace (M k) := borel (M k)
private local instance skI55 (k : ℕ) : BorelSpace (M k) := ⟨rfl⟩
/-- Ledger `Lem15.10` (label `Lem_nu_Pstar_bound`, TeX line 4668). Restates the type of
`exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point` (namespace
`RicciFlow.Bamler.Structure`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_10
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := I) (M := M k) (D k))
    (hinterval : ∀ k, OrdConnected (D k).carrier)
    (hregular : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hflow : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {a u v T Y L δ m σ : ℝ}
    (hT : ∀ k, IsGreatest (D k).carrier T) (hslab : ∀ k, Icc a T ⊆ (D k).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a) (hspan : T - u ≤ L)
    (hm : 0 < m) (hgap : m ≤ T - v) (hσ : 0 < σ) (p : ∀ k, M k)
    (hN : ∀ k, -Y ≤ pointedNashEntropy (S k).base.metric (K k) u T (p k)) :
    have haT : a < T := by linarith only [huv, hδ, hbuffer, hm, hgap]
    haveI : ∀ k, PreconnectedSpace (M k) :=
      fun k => (hK k a T haT (hslab k)).preconnectedSpace haT
    haveI : ∀ k, ConnectedSpace (M k) := fun k => ⟨⟨p k⟩⟩
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier := fun k =>
      MetricFlowPair.ofConjugateHeatFlowSupport
        ((metricFlowOfRicciFlowOn (hinterval k) (hflow k) (hK k)).conjugateHeatKernelOfGreatest
          (hT k) (p k))
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) :=
        fun o => match o with | none => Pinf | some k => sources k
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times → a ∈ Pinf.times →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
          ∀ (w : Pinf.times), v < (w : ℝ) →
          ∀ (z : Pinf.flow.SpaceTime), a + σ ≤ (z.time : ℝ) →
            ∀ (s : Pinf.times), (s : ℝ) ∈ Icc u v →
              ∀ (r : ℝ≥0), (r : ℝ) ^ 2 ≤ σ / 4 →
                ∃ hb : (z.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                  (Pinf.conjugate.probability s : Measure _) {y |
                    (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈
                      parabolicNeighborhood Pinf.flow z r (r ^ 2) (r ^ 2) hb} ≤
                    ENNReal.ofReal (transportSliceKernelMassConstant (Module.finrank ℝ E)
                      Y L δ (m / 2) 3 2 3 1 * (r : ℝ) ^ Module.finrank ℝ E) :=
  RicciFlow.Bamler.Structure.exists_unitParabolicNeighborhood_mass_bound_at_every_limit_point S
    hinterval hregular hflow hK hT hslab huv hδ hbuffer hspan hm hgap hσ p hN
end RicciFlow.Bamler.Structure
end
end

-- Lem15.22 (proves)
--   from `RicciFlow.Bamler.MetricFlow.PointConvergenceCover`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology NNReal
namespace Bamler.MetricFlow.Correspondence
universe u v
variable {I : Option ℕ → Set ℝ} {A : Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)}
  {C : Correspondence.{u, v} F A}
/-- Ledger `Lem15.22` (label `Lem_pass_covering_limit`, TeX line 4869). Restates the type of
`exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers` (namespace
`Bamler.MetricFlow.Correspondence`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_22
    (hC : ∀ a b, Icc a b ⊆ I none → volume (Icc a b \ A) = 0)
    (hTimes : (I none).OrdConnected)
    (hadmit : ∀ a b, Icc a b ⊆ I none → ∀ᶠ n in atTop, Icc a b ⊆ I (some n))
    (x : ∀ o, (F o).SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hfixed : ∀ n, ((x (some n)).time : ℝ) = (x none).time)
    (htop : ∀ n, IsGreatest (I (some n)) ((x (some n)).time : ℝ))
    {A₀ A₁ m₀ m₁ r : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ I none)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ I none)
    (hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ I none)
    (S : ∀ o, Set (F o).SpaceTime) (N : ℕ)
    (happrox : ∀ z ∈ S none, ∃ y : ∀ o, (F o).SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (F (some n)).SpaceTime,
      c.card ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ I (some n),
          z ∈ (F (some n)).parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ I (some n),
              z ∈ (F (some n)).parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp) :
    ∃ c : Finset (F none).SpaceTime,
      (c : Set _) ⊆ S none ∩ (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      c.card ≤ N ∧ ∀ z ∈ S none ∩
        (F none).parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I none,
          z ∈ (F none).parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp :=
  exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers hC hTimes
    hadmit x hx hfixed htop hA hm hr hbase₀ hbase₁ hdeep S N happrox hcover
end Bamler.MetricFlow.Correspondence
end
end

-- Lem15.22 (proves)
--   from `RicciFlow.Bamler.Structure.ParabolicNeighborhoodLocalizedCover`
section
set_option autoImplicit false
noncomputable section
open Set Filter
open Bamler Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Topology NNReal
namespace RicciFlow.Bamler.Structure
universe u v
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}
/-- Ledger `Lem15.22` (label `Lem_pass_covering_limit`, TeX line 4869). Restates the type of
`exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers` (namespace
`RicciFlow.Bamler.Structure`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem15_22_2
    (hconv : MetricFlowPair.ConvergesWithinOnCompacts P C J)
    (hTimes : (P none).times.OrdConnected)
    (hfull : ∀ n, I (some n) ⊆ (P (some n)).times)
    (x : ∀ o, (P o).flow.SpaceTime)
    (hx : C.PointConvergesWithin (fun o => (x o).time) (fun o => (x o).point) ∅)
    (hfixed : ∀ n, ((x (some n)).time : ℝ) = (x none).time)
    (htop : ∀ n, IsGreatest (P (some n)).times ((x (some n)).time : ℝ))
    {A₀ A₁ m₀ m₁ r : ℝ≥0} (hA : A₀ < A₁) (hm : m₀ < m₁) (hr : 0 < r)
    (hbase₀ : ((x none).time : ℝ) - m₀ ∈ (P none).times)
    (hbase₁ : ((x none).time : ℝ) - m₁ ∈ (P none).times)
    (hdeep : ((x none).time : ℝ) - m₀ - (r ^ 2 : ℝ≥0) ∈ (P none).times)
    (S : ∀ o, Set (P o).flow.SpaceTime) (N : ℕ)
    (happrox : ∀ z ∈ S none, ∃ y : ∀ o, (P o).flow.SpaceTime,
      y none = z ∧ C.PointConvergesWithin (fun o => (y o).time) (fun o => (y o).point) ∅ ∧
        ∀ᶠ n in atTop, y (some n) ∈ S (some n))
    (hcover : ∀ᶠ n in atTop, ∃ c : Finset (P (some n)).flow.SpaceTime,
      c.card ≤ N ∧ ∀ z ∈ S (some n),
        ∀ hb : ((x (some n)).time : ℝ) - m₁ ∈ (P (some n)).times,
          z ∈ (P (some n)).flow.parabolicNeighborhood (x (some n)) A₁ m₁ 0 hb →
            ∃ p ∈ c, ∃ hp : (p.time : ℝ) - ((r / 8) ^ 2 : ℝ≥0) ∈ (P (some n)).times,
              z ∈ (P (some n)).flow.parabolicNeighborhood p (r / 8)
                ((r / 8) ^ 2) ((r / 8) ^ 2) hp) :
    ∃ c : Finset (P none).flow.SpaceTime,
      (c : Set _) ⊆ S none ∩ (P none).flow.parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀ ∧
      c.card ≤ N ∧ ∀ z ∈ S none ∩
        (P none).flow.parabolicNeighborhood (x none) A₀ m₀ 0 hbase₀,
        ∃ p ∈ c, ∃ hp : (p.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P none).times,
          z ∈ (P none).flow.parabolicNeighborhood p r (r ^ 2) (r ^ 2) hp :=
  exists_finset_localized_parabolicNeighborhood_cover_of_convergent_source_covers hconv hTimes
    hfull x hx hfixed htop hA hm hr hbase₀ hbase₁ hdeep S N happrox hcover
end RicciFlow.Bamler.Structure
end
end

-- Prop15.24 (proves)
--   from `RicciFlow.Bamler.Structure.StrongQuantitativeLimitStratum`
section
set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology ENNReal
universe u v
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
namespace Bamler.SmoothFlow
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  {D : ℕ → RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := M i) (D i))
  (hi : ∀ i, OrdConnected (D i).carrier)
  (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
  (K : ∀ i, KernelFunction (M i))
  (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
  {Iinf A : Set ℝ} (Finf : MetricFlow.{u} Iinf)
variable (C : MetricFlow.Correspondence.{u, v}
  (I := fun o : Option ℕ => o.elim Iinf (fun i => (D i).carrier))
  ((fun o => match o with
    | none => Finf | some i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)) :
      ∀ o : Option ℕ, MetricFlow.{u} (o.elim Iinf (fun i => (D i).carrier))) A)
/-- Ledger `Prop15.24` (label `Prop_prelim_quanti_strat_XX`, TeX line 4903). Restates the type of
`Bamler.SmoothFlow.not_mem_strongQuantitativeLimitStratum_iff` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop15_24
    {ε σ : ℝ} (hσ : 0 < σ) (hσε : σ < ε) (k : ℕ) (z : Finf.SpaceTime) :
    z ∉ strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ↔
      ∃ (x : ∀ i, M i) (t : ∀ i, (D i).carrier) (r : ℕ → ℝ),
        C.PointConvergesWithin
          (fun o => match o with | none => z.time | some i => t i)
          (fun o => match o with | none => z.point | some i => x i) ∅ ∧
        (∀ i, r i ∈ Ioo σ ε) ∧ ∃ᶠ i in atTop,
          (IsAlmostSelfsimilar (S i) (K i) (t i) ε (r i) (x i) ∧
            IsStronglySplit (S i).base.metric (K i) (t i) ε (r i) (x i) ((k : ℤ) + 1)) ∨
          (IsAlmostSelfsimilar (S i) (K i) (t i) ε (r i) (x i) ∧
            IsScaleNormalizedAlmostStatic (S i) (K i) (t i) ε (r i) (x i) ∧
            IsStronglySplit (S i).base.metric (K i) (t i) ε (r i) (x i) ((k : ℤ) - 1)) :=
  Bamler.SmoothFlow.not_mem_strongQuantitativeLimitStratum_iff S hi hf K hK Finf C hσ hσε k z
end Bamler.SmoothFlow
end
end

-- Prop15.24 (proves)
--   from `RicciFlow.Bamler.Structure.ContinuousStrongQuantitativeLimitCover`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Structure RicciFlow.Bamler.Entropy
open Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
namespace Bamler.SmoothFlow
universe u v
variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
  [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
/-- Ledger `Prop15.24` (label `Prop_prelim_quanti_strat_XX`, TeX line 4903). Restates the type of
`exists_finset_strongQuantitativeLimitStratum_cover_with_continuous_bound` (namespace
`Bamler.SmoothFlow`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop15_24_2
    {D : ℕ → RealTimeInterval} (S : ∀ i, SolutionOn (I := I) (M := M i) (D i))
    (hi : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
    (K : ∀ i, KernelFunction (M i))
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    {T Y τ₀ ε : ℝ} (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
    (hτ₀ : 0 < τ₀) (hanchor : ∀ i, T - τ₀ ∈ (D i).carrier)
    (hN : ∀ i, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
    {Iinf : Set ℝ} (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
    (pinf : Finf.Slice ⟨T, hTinf.1⟩) (hI : Iinf.OrdConnected)
    (hHinf : Finf.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
      Measure (Finf.Slice t)).support = univ) :
    let F : ∀ i, MetricFlow.{u} (D i).carrier :=
      fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
    let μ : ∀ i, (F i).ConjugateHeatFlow :=
      fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
    let ν := Finf.conjugateHeatKernelOfGreatest hTinf pinf
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some i => F i
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
        Tendsto (fun i => (C.restrictTime
          (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some i) none (μ i) ν ∅) atTop (𝓝 0)) →
      ∀ (k : ℕ) (A Tm σ : ℝ≥0),
        ∀ (hε : ε ∈ Ioo (0 : ℝ) 1) (_ : (σ : ℝ) ∈ Ioo (0 : ℝ) ε),
        ∀ hpast : T - (Tm : ℝ) - ε ^ 2 ∈ Iinf,
        let o : Finf.SpaceTime := ⟨⟨T, hTinf.1⟩, pinf⟩
        let hbase : T - (Tm : ℝ) ∈ Iinf :=
          hI.out hpast hTinf.1
            ⟨by nlinarith only [sq_nonneg ε], sub_le_self _ Tm.coe_nonneg⟩
        let Q := strongQuantitativeLimitStratum S hi hf K hK Finf C ε σ k ∩
          Finf.parabolicNeighborhood o A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ continuousStrongQuantitativeLimitCoverConstant
            (Module.finrank ℝ E) ((Y, ⟨τ₀, hτ₀⟩), (A, Tm), ⟨ε, hε.1⟩) *
            (σ : ℝ) ^ (-(k : ℝ) - ε) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (σ ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q σ (σ ^ 2) (σ ^ 2) hq :=
  Bamler.SmoothFlow.exists_finset_strongQuantitativeLimitStratum_cover_with_continuous_bound S
    hi hregular hf K hK hT pole hτ₀ hanchor hN Finf hTinf pinf hI hHinf hν
end Bamler.SmoothFlow
end
end

-- Prop15.26 (conditional)
--   from `RicciFlow.Bamler.Structure.ContinuousOriginalRadiusSublevelCover`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
private local instance skI56 {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- Ledger `Prop15.26` (label `Prop_cover_sublevel_tdrrm`, TeX line 4931). Restates the type of
`exists_continuous_originalRadius_sublevel_cover` (namespace
`RicciFlow.Bamler.Structure.CanonicalSplittingRegularity`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop15_26
    {n Δ : ℕ} [NeZero n] (h : SK.Aspt15_6.{u} n Δ) :
    ∃ r₀ C₀ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ), ∀ q,
    let Y := q.1.1
    let τ₀ : ℝ := q.1.2
    let A : ℝ≥0 := q.2.1.1
    let Tm : ℝ≥0 := q.2.1.2
    let η : ℝ := q.2.2
    r₀ q ∈ Ioo (0 : ℝ) 1 ∧ 1 < C₀ q ∧
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
      [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M i) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (M i))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (T : ℝ) (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
      (_hanchor : ∀ i, T - τ₀ ∈ (D i).carrier)
      (_hN : ∀ i, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
      (Iinf : Set ℝ) (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
      (pinf : Finf.Slice ⟨T, hTinf.1⟩) (_hI : Iinf.OrdConnected)
      (_hHinf : Finf.IsHConcentrated (bamlerHn n))
      (_hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
        Measure (Finf.Slice t)).support = univ),
    let F : ∀ i, MetricFlow.{u} (D i).carrier :=
      fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
    let μ : ∀ i, (F i).ConjugateHeatFlow :=
      fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
    let ν := Finf.conjugateHeatKernelOfGreatest hTinf pinf
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some i => F i
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
        Tendsto (fun i => (C.restrictTime
          (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some i) none (μ i) ν ∅) atTop (𝓝 0)) →
      ∀ R : Finf.SpaceTime → ℝ≥0∞,
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < T →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, M i),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) →
        T - (Tm : ℝ) - η ^ 2 ∈ Iinf →
        ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) (r₀ q) →
        ∀ (k : ℕ), (k : ℤ) = (n : ℤ) + 2 - Δ →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        let Q : Set Finf.SpaceTime :=
          {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
            Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ q * (r : ℝ) ^ (-(k : ℝ) - η) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq :=
  CanonicalSplittingRegularity.exists_continuous_originalRadius_sublevel_cover h
end RicciFlow.Bamler.Structure
end
end

-- Prop15.26 (conditional)
--   from `RicciFlow.Bamler.Structure.ContinuousEventualOriginalRadiusSublevelCover`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry Bamler
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler.SmoothFlow Bamler.MetricFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u v
namespace RicciFlow.Bamler.Structure
private local instance skI57 {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
/-- Ledger `Prop15.26` (label `Prop_cover_sublevel_tdrrm`, TeX line 4931). Restates the type of
`exists_continuous_eventual_originalRadius_sublevel_cover` (namespace
`RicciFlow.Bamler.Structure.CanonicalSplittingRegularity`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop15_26_2
    {n Δ : ℕ} [NeZero n] (h : SK.Aspt15_6.{u} n Δ) :
    ∃ r₀ C₀ : C((ℝ × Ioi (0 : ℝ)) × (ℝ≥0 × ℝ≥0) × Ioi (0 : ℝ), ℝ), ∀ q,
    let Y := q.1.1
    let τ₀ : ℝ := q.1.2
    let A : ℝ≥0 := q.2.1.1
    let Tm : ℝ≥0 := q.2.1.2
    let η : ℝ := q.2.2
    r₀ q ∈ Ioo (0 : ℝ) 1 ∧ 1 < C₀ q ∧
    ∀ (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)]
      [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
      [∀ i, IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (M i)]
      [∀ i, T2Space (M i)] [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
      (D : ℕ → RealTimeInterval)
      (S : ∀ i, SolutionOn (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) (M := M i) (D i))
      (hi : ∀ i, OrdConnected (D i).carrier)
      (_hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
      (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
      (K : ∀ i, KernelFunction (M i))
      (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
      (T : ℝ) (hT : ∀ i, IsGreatest (D i).carrier T) (pole : ∀ i, M i)
      (_hanchor : ∀ᶠ i in atTop, T - τ₀ ∈ (D i).carrier)
      (_hN : ∀ᶠ i in atTop, -Y ≤ pointedNashEntropy (S i).base.metric (K i) (T - τ₀) T (pole i))
      (Iinf : Set ℝ) (Finf : MetricFlow.{u} Iinf) (hTinf : IsGreatest Iinf T)
      (pinf : Finf.Slice ⟨T, hTinf.1⟩) (_hI : Iinf.OrdConnected)
      (_hHinf : Finf.IsHConcentrated (bamlerHn n))
      (_hν : ∀ t, ((Finf.conjugateHeatKernelOfGreatest hTinf pinf).probability t :
        Measure (Finf.Slice t)).support = univ),
    let F : ∀ i, MetricFlow.{u} (D i).carrier :=
      fun i => metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)
    let μ : ∀ i, (F i).ConjugateHeatFlow :=
      fun i => (F i).conjugateHeatKernelOfGreatest (hT i) (pole i)
    let ν := Finf.conjugateHeatKernelOfGreatest hTinf pinf
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
    let full : ∀ o, MetricFlow.{u} (domains o) := fun o => match o with
      | none => Finf | some i => F i
    ∀ C : Correspondence.{u, v} full Iinf,
      (∀ a b : ℝ, Icc a b ⊆ Iinf →
        (∀ᶠ i in atTop, Icc a b ⊆ (D i).carrier) ∧
        Tendsto (fun i => (C.restrictTime
          (inter_subset_left : Iinf ∩ Icc a b ⊆ Iinf)).fDistanceWithin
          (some i) none (μ i) ν ∅) atTop (𝓝 0)) →
      ∀ R : Finf.SpaceTime → ℝ≥0∞,
        (∀ z : Finf.SpaceTime, (z.time : ℝ) < T →
          ∀ (t : ∀ i, (D i).carrier) (x : ∀ i, M i),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some i => t i)
              (fun o => match o with | none => z.point | some i => x i) ∅ →
            Tendsto (fun i => curvatureRadius (S i) (x i) (t i)) atTop (𝓝 (R z))) →
        T - (Tm : ℝ) - η ^ 2 ∈ Iinf →
        ∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) (r₀ q) →
        ∀ (k : ℕ), (k : ℤ) = (n : ℤ) + 2 - Δ →
        ∀ hbase : T - (Tm : ℝ) ∈ Iinf,
        let Q : Set Finf.SpaceTime :=
          {z | (z.time : ℝ) < T ∧ R z ≤ (r : ℝ≥0∞)} ∩
            Finf.parabolicNeighborhood ⟨⟨T, hTinf.1⟩, pinf⟩ A Tm 0 hbase
        ∃ c : Finset Finf.SpaceTime, (c : Set _) ⊆ Q ∧
          (c.card : ℝ) ≤ C₀ q * (r : ℝ) ^ (-(k : ℝ) - η) ∧
          ∀ z ∈ Q, ∃ q ∈ c,
            ∃ hq : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Iinf,
              z ∈ Finf.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hq :=
  CanonicalSplittingRegularity.exists_continuous_eventual_originalRadius_sublevel_cover h
end RicciFlow.Bamler.Structure
end
end

-- Thm15.28 (proves)
--   from `RicciFlow.Bamler.Structure.SelectedOriginalRadiusNullity`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure
private local instance skI58 {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf
/-- Ledger `Thm15.28` (label `Thm_SS_dimension_bound_limit`, TeX line 4988). Restates the type of
`RicciFlow.Bamler.Structure.exists_canonical_original_radius_ae_nullity` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Thm15_28
    {n : ℕ} [NeZero n] :
  ∀
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hfuture : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsFutureContinuous)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (_hleft : ∀ k, ∀ t ∈ (D k).carrier, ∃ s ∈ (D k).carrier, s < t)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∃ ρ : ℕ → ℕ, StrictMono ρ ∧
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        let Cρ := reindexOriginalSources Pinf F μ ρ C
        let domainsρ : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D (ρ k)).carrier)
        let Pρ : ∀ o, MetricFlowPair.{u} (domainsρ o) := fun o => match o with
          | none => Pinf | some k => sources (ρ k)
        ∃ C1 : Correspondence.{u, v} (fun o => (Pρ o).flow) Iinf,
          HEq C1 (Cρ.restrictSourceSupport (fun k => μ (ρ k))) ∧ C1.times = Cρ.times ∧
          MetricFlowPair.ConvergesWithinOnCompacts Pρ C1 ∅ ∧
          ∃ (hI : ∀ o, (Pρ o).times.OrdConnected)
            (hIn : ∀ o, (Pρ o).times.Nontrivial) (hcompat : RegularPartsCompatible Pρ),
          ∃ R : Pinf.flow.SpaceTime → ℝ≥0∞,
            ContinuousOn R {z | (z.time : ℝ) < T} ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (R z = 0 ↔ z ∉ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              (0 < R z ↔ z ∈ smoothSet C1 ∅ hI hIn hcompat)) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ xs : ∀ k, (Pρ (some k)).flow.SpaceTime,
                C1.PointConvergesWithin (fun o => (extend z xs o).time)
                  (fun o => (extend z xs o).point) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (xs k).point.val (xs k).time)
                  atTop (𝓝 (R z))) ∧
            (∀ z : Pinf.flow.SpaceTime, (z.time : ℝ) < T →
              ∀ (t : ∀ k, (D (ρ k)).carrier) (x : ∀ k, M (ρ k)),
                Cρ.PointConvergesWithin
                  (fun o => match o with | none => z.time | some k => t k)
                  (fun o => match o with | none => z.point | some k => x k) ∅ →
                Tendsto (fun k => curvatureRadius (S (ρ k)) (x k) (t k)) atTop (𝓝 (R z))) ∧
            ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
              ∀ t : Pinf.times, (t : ℝ) < T → (t : ℝ) ∈ G →
                (Pinf.conjugate.probability t : Measure (Pinf.flow.Slice t))
                  {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} = 0 ∧
                Pinf.flow.IsMeasureZeroSubset t
                  {y | (⟨t, y⟩ : Pinf.flow.SpaceTime) ∉
                    smoothSet C1 ∅ hI hIn hcompat} :=
  RicciFlow.Bamler.Structure.exists_canonical_original_radius_ae_nullity
end RicciFlow.Bamler.Structure
end
end

-- Thm15.28 (proves)
--   from `RicciFlow.Bamler.Structure.PrescribedOriginalRadiusNullity`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u v
namespace RicciFlow.Bamler.Structure
private local instance skI59 {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelOf
attribute [local instance] RicciFlow.Analysis.Heat.SmoothKernel.borelSpace_borelOf
/-- Ledger `Thm15.28` (label `Thm_SS_dimension_bound_limit`, TeX line 4988). Restates the type of
`RicciFlow.Bamler.Structure.original_radius_ae_nullity_of_original_point_convergence` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Thm15_28_2
    {n : ℕ} [NeZero n] :
  ∀
    {M : ℕ → Type u} [∀ k, TopologicalSpace (M k)]
    [∀ k, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M k)]
    [∀ k, IsManifold (𝓡 n) ∞ (M k)] [∀ k, T2Space (M k)]
    [∀ k, CompactSpace (M k)] [∀ k, ConnectedSpace (M k)]
    {Iinf : Set ℝ} (FInf : MetricFlow.{u} Iinf) (νInf : FInf.ConjugateHeatFlow)
    (_hiInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times.OrdConnected)
    (_hleftInf : ∀ t ∈ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, ∃ s ∈
      (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times, s < t)
    (_hHInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.IsHConcentrated (bamlerHn n))
    {D : ℕ → RealTimeInterval} (S : ∀ k, SolutionOn (I := 𝓡 n) (M := M k) (D k))
    (hi : ∀ k, OrdConnected (D k).carrier)
    (_hreg : ∀ k, interior (D k).carrier ⊆ (D k).regular)
    (hf : ∀ k, RicciFlow.Geometry.Flow.IsRicciFlowOn (S k).base.metric (D k).carrier)
    {K : ∀ k, KernelFunction (M k)}
    (hK : ∀ k, IsEvolvingHeatKernelOn (S k).base.metric (D k).carrier (K k))
    {T τ₀ Y : ℝ} (hTInf : IsGreatest (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times T)
    (hT : ∀ k, IsGreatest (D k).carrier T) (_hτ₀ : 0 < τ₀)
    (_hpoint : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).HasSingletonSlice T)
    (_hanchor : ∀ᶠ k in atTop, T - τ₀ ∈ (D k).carrier)
    (_hincl : ∀ a b, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times → ∀ᶠ k in
      atTop, Icc a b ⊆ (D k).carrier)
    (_pInf : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.Slice ⟨T, hTInf.1⟩) (p : ∀ k, M
      k)
    (_hN : ∀ᶠ k in atTop, -Y ≤ pointedNashEntropy (S k).base.metric (K k) (T - τ₀) T (p k)) ,
    let F : ∀ k, MetricFlow.{u} (D k).carrier :=
      fun k => metricFlowOfRicciFlowOn (hi k) (hf k) (hK k)
    let μ : ∀ k, (F k).ConjugateHeatFlow :=
      fun k => (F k).conjugateHeatKernelOfGreatest (hT k) (p k)
    let sources : ∀ k, MetricFlowPair.{u} (D k).carrier :=
      fun k => MetricFlowPair.ofConjugateHeatFlowSupport (μ k)
    let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun k => (D k).carrier)
    let P : ∀ o, MetricFlowPair.{u} (domains o) :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf)
        | some k => sources k
    let full : ∀ o, MetricFlow.{u} (P o).times :=
      fun o => match o with
        | none => (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow
        | some k => F k
    ∀ C : Correspondence.{u, v} full (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times,
      (∀ a b : ℝ, Icc a b ⊆ (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times →
        Tendsto (fun k => (C.restrictTime (inter_subset_left :
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times ∩ Icc a b ⊆
          (MetricFlowPair.ofConjugateHeatFlowSupport νInf).times)).fDistanceWithin
          (some k) none (μ k) (MetricFlowPair.ofConjugateHeatFlowSupport νInf).conjugate ∅) atTop
            (𝓝 0)) →
      ∀ R : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime → ℝ≥0∞,
        (∀ z : (MetricFlowPair.ofConjugateHeatFlowSupport νInf).flow.SpaceTime,
          (z.time : ℝ) < T →
          ∀ (t : ∀ k, (D k).carrier) (x : ∀ k, M k),
            C.PointConvergesWithin
              (fun o => match o with | none => z.time | some k => t k)
              (fun o => match o with | none => z.point | some k => x k) ∅ →
            Tendsto (fun k => curvatureRadius (S k) (x k) (t k)) atTop (𝓝 (R z))) →
        let Pinf := MetricFlowPair.ofConjugateHeatFlowSupport νInf
        ∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
          ∀ t : Pinf.times, (t : ℝ) < T → (t : ℝ) ∈ G →
            (Pinf.conjugate.probability t : Measure (Pinf.flow.Slice t))
              {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} = 0 ∧
            Pinf.flow.IsMeasureZeroSubset t
              {y | R (⟨t, y⟩ : Pinf.flow.SpaceTime) = 0} :=
  RicciFlow.Bamler.Structure.original_radius_ae_nullity_of_original_point_convergence
end RicciFlow.Bamler.Structure
end
end

-- Thm15.28 (conditional)
--   from `RicciFlow.Bamler.Structure.OriginalRadiusNullity`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open Bamler Bamler.MetricFlow Bamler.SmoothFlow Bamler.MetricFlow.Correspondence
open scoped Manifold ContDiff Topology ENNReal NNReal BigOperators
attribute [local instance] Classical.propDecidable
universe u v
namespace RicciFlow.Bamler.Structure
private local instance skI60 {n : ℕ} [NeZero n] :
    NeZero (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
  ⟨by rw [finrank_euclideanSpace_fin]; exact NeZero.ne n⟩
variable {n Δ : ℕ} [NeZero n]
    {M : ℕ → Type u} [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace (EuclideanSpace ℝ (Fin n)) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, CompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    {D : ℕ → RealTimeInterval}
private local instance skI61 (i : ℕ) : MeasurableSpace (M i) := borel (M i)
private local instance skI62 (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩
/-- Ledger `Thm15.28` (label `Thm_SS_dimension_bound_limit`, TeX line 4988). Restates the type of
`RicciFlow.Bamler.Structure.radius_zero_local_nullity_of_original_sequence_sublevel_covers` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Thm15_28
    (S : ∀ i, SolutionOn (I := 𝓡 n) (M := M i) (D i))
    (hi : ∀ i, OrdConnected (D i).carrier)
    (hregular : ∀ i, interior (D i).carrier ⊆ (D i).regular)
    (hf : ∀ i, RicciFlow.Geometry.Flow.IsRicciFlowOn (S i).base.metric (D i).carrier)
    {K : ∀ i, KernelFunction (M i)}
    (hK : ∀ i, IsEvolvingHeatKernelOn (S i).base.metric (D i).carrier (K i))
    {a u v T Y L δ m σ r₀ C₀ η : ℝ}
    (hT : ∀ i, IsGreatest (D i).carrier T)
    (hslab : ∀ i, Icc a T ⊆ (D i).carrier)
    (huv : u ≤ v) (hδ : 0 < δ) (hbuffer : δ ≤ u - a)
    (hspan : T - u ≤ L) (hm : 0 < m) (hgap : m ≤ T - v)
    (hσ : 0 < σ) (p : ∀ i, M i)
    (hN : ∀ i, -Y ≤ pointedNashEntropy (S i).base.metric (K i) u T (p i))
    (hr₀ : 0 < r₀) (hC₀ : 0 ≤ C₀) (hη : 0 < η) (hηΔ : η < (Δ : ℝ)) :
    ∀ {Iinf 𝓐 J : Set ℝ} (Pinf : MetricFlowPair.{u} Iinf),
      let sources : ∀ i, MetricFlowPair.{u} (D i).carrier := fun i =>
        MetricFlowPair.ofConjugateHeatFlowSupport
          ((metricFlowOfRicciFlowOn (hi i) (hf i) (hK i)).conjugateHeatKernelOfGreatest
            (hT i) (p i))
      let domains : Option ℕ → Set ℝ := fun o => o.elim Iinf (fun i => (D i).carrier)
      let P : ∀ o, MetricFlowPair.{u} (domains o) := fun o =>
        match o with | none => Pinf | some i => sources i
      ∀ (C : Correspondence.{u, v} (fun o => (P o).flow) 𝓐),
        MetricFlowPair.ConvergesWithinOnCompacts P C J →
        OrdConnected Iinf → OrdConnected Pinf.times → a ∈ Pinf.times →
        ∀ {Hc : ℝ≥0}, Pinf.flow.IsHConcentrated Hc →
        ∀ (w : Pinf.times), v < (w : ℝ) →
        ∀ (R : Pinf.flow.SpaceTime → ℝ≥0∞) (U : Set Pinf.flow.SpaceTime),
          (∀ z ∈ U, a + σ ≤ (z.time : ℝ)) →
          (∀ (r : ℝ≥0), (r : ℝ) ∈ Ioc (0 : ℝ) r₀ →
            ∃ c : Finset Pinf.flow.SpaceTime,
              (c : Set _) ⊆ {z | z ∈ U ∧ R z ≤ (r : ℝ≥0∞)} ∧
              (c.card : ℝ) ≤ C₀ * (r : ℝ) ^ (-(n : ℝ) - 2 + (Δ : ℝ) - η) ∧
              ∀ z ∈ U, R z ≤ (r : ℝ≥0∞) →
                ∃ q ∈ c, ∃ hb : (q.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ Pinf.times,
                  z ∈ Pinf.flow.parabolicNeighborhood q r (r ^ 2) (r ^ 2) hb) →
          (∃ G : Set ℝ, MeasurableSet G ∧ volume Gᶜ = 0 ∧
            ∀ s : Pinf.times, (s : ℝ) ∈ Icc u v → (s : ℝ) ∈ G →
              (Pinf.conjugate.probability s : Measure (Pinf.flow.Slice s))
                {y | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : Pinf.flow.SpaceTime) = 0} = 0) ∧
          (η < (Δ : ℝ) - 2 →
            ∀ s : Pinf.times, (s : ℝ) ∈ Icc u v →
              (Pinf.conjugate.probability s : Measure (Pinf.flow.Slice s))
                {y | (⟨s, y⟩ : Pinf.flow.SpaceTime) ∈ U ∧
                  R (⟨s, y⟩ : Pinf.flow.SpaceTime) = 0} = 0) :=
  RicciFlow.Bamler.Structure.radius_zero_local_nullity_of_original_sequence_sublevel_covers S hi
    hregular hf hK hT hslab huv hδ hbuffer hspan hm hgap hσ p hN hr₀ hC₀ hη hηΔ
end RicciFlow.Bamler.Structure
end
end

-- Prop17.1 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop17ConeChartsReduction`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance skI63 (N : ClosedOrientedManifold.{u} 2) : MeasurableSpace N.Carrier :=
  borel N.Carrier
private local instance skI64 (N : ClosedOrientedManifold.{u} 2) : BorelSpace N.Carrier := ⟨rfl⟩
private local instance skI65 (N : ClosedOrientedManifold.{u} 2) :
    SecondCountableTopology N.Carrier :=
  ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 2)) N.Carrier
private local instance skI66 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI67 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984). Restates the type of
`unitOneSplitStaticRadiusBound_of_oriented_cone_charts_production` (namespace
`RicciFlow.Bamler.Structure`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1
    (hdim : Module.finrank ℝ E = 4)
    (hcharts : SK.T3_ConeChartsProduction.{max u uE} E) (A : ℝ) :
    SK.Prop17_1.{u} E A :=
  RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_oriented_cone_charts_production
    hdim hcharts A
end RicciFlow.Bamler.Structure
end
end

-- Prop17.1 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop17LinkMassReduction`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
private local instance skI68 (N : ClosedOrientedManifold.{u} 2) : MeasurableSpace N.Carrier :=
  borel N.Carrier
private local instance skI69 (N : ClosedOrientedManifold.{u} 2) : BorelSpace N.Carrier := ⟨rfl⟩
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984). Restates the type of
`RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_oriented_link_mass_production` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_2
    (hdim : Module.finrank ℝ E = 4)
    (hmass : UnitOneSplitStaticOrientedLinkMassProduction.{max u uE} E) (A : ℝ) :
    SK.Prop17_1.{u} E A :=
  RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_oriented_link_mass_production hdim
    hmass A
end RicciFlow.Bamler.Structure
end
end

-- Prop17.1 (conditional)
--   from `RicciFlow.Bamler.Structure.UnitSurfaceOnlyRegularityGeneral`
section
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984). Restates the type of
`unitOneSplitStaticRadiusBound_of_oriented_surface_production_general` (namespace
`RicciFlow.Bamler.Structure`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_3
    (hdim : Module.finrank ℝ E = 4)
    (hsurface : UnitOneSplitStaticOrientedSurfaceProduction.{max u uE} E) (A : ℝ) :
    SK.Prop17_1.{u} E A :=
  unitOneSplitStaticRadiusBound_of_oriented_surface_production_general hdim hsurface A
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173Skeleton`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI70 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI71 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.prop173_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_2
    (hNorm : SK.T3_Normalization.{u} E)
    (hDisk : TwoSplitTransverseDiskStatement.{u} E)
    (hChart : SK.T3_SliceChart.{u, uE})
    (hTen : SK.Lem17_59.{u} E)
    (hCone : SelectedFiberConeLinkStatement.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_of_children hNorm hDisk hChart hTen hCone
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (proves)
--   from `RicciFlow.Bamler.Structure.Prop173Normalization`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI72 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI73 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
variable [NeZero (Module.finrank ℝ E)]
omit [NeZero (Module.finrank ℝ E)] in
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.twoSplitInteriorPoleNormalization` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop17_3_1
    :
    SK.T3_Normalization.{u} E :=
  RicciFlow.Bamler.Structure.twoSplitInteriorPoleNormalization
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173ConeLink`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI74 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI75 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.selectedFiberConeLink_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_3
    (hCharts : SK.T3_ConeLinkCharts.{u} E)
    (hComplete : TwoSplitConeLinkCompletenessStatement.{u} E) :
    SelectedFiberConeLinkStatement.{u} E :=
  RicciFlow.Bamler.Structure.selectedFiberConeLink_of_children hCharts hComplete
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173ConeCompleteness`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.twoSplitConeLinkCompleteness_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_4
    (hPts : SK.T3_FiberPoints.{u} E)
    (hChords : SK.T3_FloorChords.{u} E) :
    TwoSplitConeLinkCompletenessStatement.{u} E :=
  RicciFlow.Bamler.Structure.twoSplitConeLinkCompleteness_of_children hPts hChords
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (proves)
--   from `RicciFlow.Bamler.Structure.Prop173ConeFiberPoints`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.twoSplitConeFiberPoints` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop17_3_2
    : SK.T3_FiberPoints.{u} E :=
  RicciFlow.Bamler.Structure.twoSplitConeFiberPoints
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (proves)
--   from `RicciFlow.Bamler.Structure.Prop173ConeLink`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI76 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI77 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.NormalizedTwoSplitRows.exists_entropy_gap` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop17_3_3
    (hdim : Module.finrank ℝ E = 4)
    {A : ℝ} {X : ℕ → ClosedUnitRicciSource.{u} E} {δ : ℕ → ℝ}
    {y : ∀ i, Fin 2 → ℝ → (X i).data.M → ℝ} (h : NormalizedTwoSplitRows A X δ y)
    (hrad : Tendsto (fun i => (X i).radius) atTop (𝓝 0)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in atTop, (X i).entropy < -ε :=
  RicciFlow.Bamler.Structure.NormalizedTwoSplitRows.exists_entropy_gap hdim h hrad
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173Corollaries`
section
set_option autoImplicit false
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.unitTwoSplitStaticRadiusBound_of_prop173` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_5
    (h : SK.Prop17_3.{u} E)
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) : UnitTwoSplitStaticRadiusBound.{u} E A :=
  RicciFlow.Bamler.Structure.unitTwoSplitStaticRadiusBound_of_prop173 h hdim A
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173EveryScale`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.twoSplitStaticRadiusBoundAllScales_of_prop173` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_6
    (h : SK.Prop17_3.{u} E)
    (hdim : Module.finrank ℝ E = 4) (A : ℝ) : TwoSplitStaticRadiusBoundAllScales.{u} E A :=
  RicciFlow.Bamler.Structure.twoSplitStaticRadiusBoundAllScales_of_prop173 h hdim A
end RicciFlow.Bamler.Structure
end
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173AreaAssembly`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI78 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI79 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.prop173_frontier` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3
    (hArea : SK.T3_Area.{u, uE})
    (hChart : SK.T3_SliceChart.{u, uE})
    (hImp : SK.T3_FactorTenImprovement.{u} E)
    (hCharts : SK.T3_ConeLinkCharts.{u} E)
    (hChords : SK.T3_FloorChords.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_frontier hArea hChart hImp hCharts hChords
end RicciFlow.Bamler.Structure
end
end

-- Lem17.34 (conditional)
--   from `RicciFlow.Bamler.Structure.SelectedFiberSliceChart`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
/-- Ledger `Lem17.34` (label `Lem_almost_eucl_slice_loc`, TeX line 6493). Restates the type of
`RicciFlow.Bamler.Structure.selectedFiberSliceChartStatement_of_c1Approximation` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Lem17_34
    (hC : SliceChartC1ApproximationStatement.{u, uE}) :
    SK.T3_SliceChart.{u, uE} :=
  RicciFlow.Bamler.Structure.selectedFiberSliceChartStatement_of_c1Approximation hC
end RicciFlow.Bamler.Structure
end
end

-- Lem17.34 (conditional)
--   from `RicciFlow.Bamler.Structure.SliceChartC1Approximation`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
/-- Ledger `Lem17.34` (label `Lem_almost_eucl_slice_loc`, TeX line 6493). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartC1Approximation_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Lem17_34_2
    (hGram : SK.T3_GramPoint.{u, uE})
    (hOsc : SK.T3_Oscillation.{u, uE}) :
    SliceChartC1ApproximationStatement.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartC1Approximation_of_children hGram hOsc
end RicciFlow.Bamler.Structure
end
end

-- Lem17.34 (proves)
--   from `RicciFlow.Analysis.Manifold.Coarea.FiberChartOfAmbientChart`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Integration.Measure
open DifferentialGeometry.Geometry.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Manifold.Coarea
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI80 : MeasurableSpace M := borel M
private local instance skI81 : BorelSpace M := ⟨rfl⟩
private local instance skI82 {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    MeasurableSpace {x : X // p x} := borel _
private local instance skI83 {X : Type*} [TopologicalSpace X] (p : X → Prop) :
    BorelSpace {x : X // p x} := ⟨rfl⟩
/-- Ledger `Lem17.34` (label `Lem_almost_eucl_slice_loc`, TeX line 6493). Restates the type of
`exists_fiber_chart_of_ambient_chart` (namespace
`RicciFlow.Analysis.Manifold.Coarea.RegularTimeTwoScalarFiber`) over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem17_34
    {g : ℝ → SmoothRiemannianMetric I M} {f h : ℝ → M → ℝ}
    {w : ℝ → M → ℝ≥0∞} {T : ℝ} {L : ℝ≥0∞}
    (z : RegularTimeTwoScalarFiber (n := 2) g f h w T L)
    (x : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second})
    (B : Matrix (Fin 2) (Fin 2) ℝ) (hB : B.det ≠ 0)
    (Lc : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    (hLc : ∀ u, ‖ContinuousLinearMap.adjoint Lc u‖ = ‖u‖)
    (ψ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I (EuclideanSpace ℝ (Fin 4)) M ∞)
    {ρ θ : ℝ} (hρ : 0 < ρ) (hθ : θ ∈ Icc (0 : ℝ) (1 / 100))
    (hψ0 : ψ 0 = x.1.1) (hψsrc : Metric.ball 0 ρ ⊆ ψ.source)
    (hψmet : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ, ∀ e,
      (1 - θ) * ‖e‖ ^ 2 ≤ (g z.time).inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e) ∧
      (g z.time).inner (ψ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) I ψ v e) ≤ (1 + θ) * ‖e‖ ^ 2)
    (hderiv : ∀ v ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 4)) ρ,
      ‖fderiv ℝ (fun v => WithLp.toLp 2 (fun i : Fin 2 =>
          B i 0 * (f z.time (ψ v) - z.first) + B i 1 * (h z.time (ψ v) - z.second))) v -
        Lc‖ ≤ θ) :
    let _ := regularLevelChartedSpace z.firstSmooth z.first z.firstRegular
    let _ := regularLevelIsManifold z.firstSmooth z.first z.firstRegular
    let gL := regularLevelMetric (g z.time) z.firstSmooth z.first z.firstRegular
    let hhL : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, ℝ) ∞
        (fun x : {x : M // f z.time x = z.first} => h z.time x.1) :=
      z.secondSmooth.comp
        (contMDiff_regularLevelInclusion z.firstSmooth z.first z.firstRegular)
    let _ : ChartedSpace (EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelChartedSpace hhL z.second z.secondRegular
    let _ : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelIsManifold hhL z.second z.secondRegular
    let gFiber : SmoothRiemannianMetric 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} :=
      regularLevelMetric gL hhL z.second z.secondRegular
    ∃ Φ : PartialDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
          {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second} ∞,
      Φ 0 = x ∧ Metric.ball 0 (2 * (ρ / 20)) ⊆ Φ.source ∧
      (∀ y : {x : {x : M // f z.time x = z.first} // h z.time x.1 = z.second},
        riemannianEDistOf gFiber x y < ENNReal.ofReal (ρ / 20) →
        ∃ v ∈ Metric.ball 0 (ρ / 20), Φ v = y) ∧
      (∀ v ∈ Metric.ball 0 (2 * (ρ / 20)), ∀ e, ‖e‖ ^ 2 ≤ 2 * gFiber.inner (Φ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)) ∧
      (∀ v ∈ Metric.ball 0 (2 * (ρ / 20)), ∀ e, gFiber.inner (Φ v)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e)
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
          𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) Φ v e) ≤ 2 * ‖e‖ ^ 2) ∧
      (∀ y ∈ Φ '' Metric.ball 0 (2 * (ρ / 20)), y.1.1 ∈ ψ '' Metric.ball 0 ρ) :=
  RegularTimeTwoScalarFiber.exists_fiber_chart_of_ambient_chart z x B hB Lc hLc ψ hρ hθ hψ0
    hψsrc hψmet hderiv
end RicciFlow.Analysis.Manifold.Coarea
end
end

-- Lem17.59 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173FactorTen`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI84 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI85 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Lem17.59` (label `Lem_curv_bound_slice`, TeX line 6981). Restates the type of
`RicciFlow.Bamler.Structure.selectedFiberFactorTen_of_passing_of_improvement` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Lem17_59
    (hPass : SK.T3_PassingPoint.{u} E)
    (hTen : SK.T3_FactorTenImprovement.{u} E) :
    SK.Lem17_59.{u} E :=
  RicciFlow.Bamler.Structure.selectedFiberFactorTen_of_passing_of_improvement hPass hTen
end RicciFlow.Bamler.Structure
end
end

-- Lem17.59 (proves)
--   from `RicciFlow.Bamler.Structure.Prop173FactorTen`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
private local instance skI86 (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M := borel _
private local instance skI87 (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩
/-- Ledger `Lem17.59` (label `Lem_curv_bound_slice`, TeX line 6981). Restates the type of
`RicciFlow.Bamler.Structure.potentialSublevelEntropyFloor` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem17_59
    : PotentialSublevelEntropyFloorStatement.{u} E :=
  RicciFlow.Bamler.Structure.potentialSublevelEntropyFloor
end RicciFlow.Bamler.Structure
end
end

-- Lem17.59 (proves)
--   from `RicciFlow.Bamler.Structure.Prop173FactorTen`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
section PointPicking
variable {E' H M : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] [TopologicalSpace H] {I : ModelWithCorners ℝ E' H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
/-- Ledger `Lem17.59` (label `Lem_curv_bound_slice`, TeX line 6981). Restates the type of
`RicciFlow.Bamler.Structure.exists_actual_potential_radius_point_picking_of_compact` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem17_59_2
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hi : D.carrier.OrdConnected) (hreg : interior D.carrier ⊆ D.regular)
    {K : KernelFunction M} {a b s T : ℝ}
    (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (has : a ≤ s) (hsT : s < T) (hTb : T ≤ b) (hs : s ∈ D.carrier) (pole : M)
    {F₀ Fiber : Type*} [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
    [TopologicalSpace Fiber] [ChartedSpace F₀ Fiber] [IsManifold 𝓘(ℝ, F₀) ∞ Fiber]
    [CompactSpace Fiber] [T2Space Fiber]
    (gFiber : SmoothRiemannianMetric 𝓘(ℝ, F₀) Fiber) (ι : Fiber → M) (hι : Continuous ι)
    {C F D₀ : ℝ} (hC : 0 ≤ C) (hD : 0 < D₀)
    (hosc : ∀ z z' : Fiber, ∀ h ∈ Ioc (0 : ℝ) (1 / 10),
      h ≤ (curvatureRadius S (ι z) s).toReal →
      Real.exp (-F / 4) / 2 < Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) →
      riemannianEDistOf gFiber z z' < ENNReal.ofReal (h / 10) →
      |Real.exp (-kernelPotential S.base.metric K s T pole (ι z) / 4) -
        Real.exp (-kernelPotential S.base.metric K s T pole (ι z') / 4)| ≤ C * h ^ (1 / 4 : ℝ))
    (p : Fiber) (hF : kernelPotential S.base.metric K s T pole (ι p) ≤ F)
    (hbad : curvatureRadius S (ι p) s <
      ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀)) :
    ∃ q : Fiber,
      Real.exp (-F / 4) / 2 <
        Real.exp (-kernelPotential S.base.metric K s T pole (ι q) / 4) ∧
      curvatureRadius S (ι q) s ≤ curvatureRadius S (ι p) s ∧
      curvatureRadius S (ι q) s <
        ENNReal.ofReal (potentialRadiusPointPickingThreshold C F D₀) ∧
      ∀ z : Fiber, riemannianEDistOf gFiber q z <
        ENNReal.ofReal (D₀ * (curvatureRadius S (ι q) s).toReal) →
        (curvatureRadius S (ι q) s).toReal / 2 ≤ (curvatureRadius S (ι z) s).toReal :=
  RicciFlow.Bamler.Structure.exists_actual_potential_radius_point_picking_of_compact S hS hi
    hreg hK has hsT hTb hs pole gFiber ι hι hC hD hosc p hF hbad
end PointPicking
end RicciFlow.Bamler.Structure
end
end

-- Lem17.59 (proves)
--   from `RicciFlow.Bamler.Structure.Prop173PassingPoint`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Geometry.Operator RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff ENNReal NNReal Topology Matrix
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance skI88 {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    MeasurableSpace X.data.M := borel _
private local instance skI89 {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) :
    BorelSpace X.data.M := ⟨rfl⟩
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Ledger `Lem17.59` (label `Lem_curv_bound_slice`, TeX line 6981). Restates the type of
`RicciFlow.Bamler.Structure.passingPointSplittingStatic` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem17_59_3
    : SK.T3_PassingPoint.{u} E :=
  RicciFlow.Bamler.Structure.passingPointSplittingStatic
end RicciFlow.Bamler.Structure
end
end

-- T3.Area (proves)
--   from `RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMass`
section
set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.Area` (label `ClosedRowAttainedAreaOfKernelMassStatement`, no TeX line (T3 child)).
Restates the type of `RicciFlow.Bamler.Structure.closedRowAttainedAreaOfKernelMass_of_ibp` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_Area
    (hibp : SK.T3_PushforwardIBP.{u, uE}) :
    SK.T3_Area.{u, uE} :=
  RicciFlow.Bamler.Structure.closedRowAttainedAreaOfKernelMass_of_ibp hibp
end RicciFlow.Bamler.Structure
end
end

-- T3.GramPoint (proves)
--   from `RicciFlow.Bamler.Structure.SliceChartGramPointAssembly`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
/-- Ledger `T3.GramPoint` (label `SliceChartGramPointStatement`, no TeX line (T3 child)). Restates
the type of `RicciFlow.Bamler.Structure.sliceChartGramPoint_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_GramPoint
    (hOsc : SK.T3_GramPointOsc.{u, uE})
    (hMass : SK.T3_GramPointMass.{u, uE}) :
    SK.T3_GramPoint.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramPoint_of_children hOsc hMass
end RicciFlow.Bamler.Structure
end
end

-- T3.Oscillation (proves)
--   from `RicciFlow.Bamler.Structure.SliceChartOscillation`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
/-- Ledger `T3.Oscillation` (label `SliceChartOscillationStatement`, no TeX line (T3 child)).
Restates the type of `RicciFlow.Bamler.Structure.sliceChartOscillation_of_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_Oscillation
    (hD : SK.T3_InteriorDerivative.{u, uE})
    (hC : SK.T3_UniformChart.{u, uE}) :
    SK.T3_Oscillation.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartOscillation_of_children hD hC
end RicciFlow.Bamler.Structure
end
end

-- T3.Endpoint (proves)
--   from `RicciFlow.Bamler.Structure.OriginalStoppingPairEndpointProof`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.Endpoint` (label `OriginalStoppingPairEndpointStatement`, no TeX line (T3 child)).
Restates the type of `RicciFlow.Bamler.Structure.originalStoppingPairEndpoint` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_Endpoint
    : SK.T3_Endpoint.{u, uE} :=
  RicciFlow.Bamler.Structure.originalStoppingPairEndpoint
end RicciFlow.Bamler.Structure
end

/-! ## Revision SK2 additions (appended; SK1 declarations above are unchanged) -/

-- T3.PushforwardIBP (proves)
--   from `RicciFlow.Bamler.Structure.ClosedRowWeightedPushforwardDerivative`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.PushforwardIBP` (label `ClosedRowWeightedPushforwardDerivativeStatement`, no TeX
line (T3 child)). Restates the type of
`RicciFlow.Bamler.Structure.closedRowWeightedPushforwardDerivative` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_PushforwardIBP
    : SK.T3_PushforwardIBP.{u, uE} :=
  RicciFlow.Bamler.Structure.closedRowWeightedPushforwardDerivative
end RicciFlow.Bamler.Structure
end

-- T3.Area (proves), and its normalized-row variant
--   from `RicciFlow.Bamler.Structure.ClosedRowAttainedAreaUnconditional`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.Area` (label `ClosedRowAttainedAreaOfKernelMassStatement`, no TeX line (T3 child)).
Restates the type of `RicciFlow.Bamler.Structure.closedRowAttainedAreaOfKernelMass` over the `SK`
nodes (unconditional). -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_Area_2
    : SK.T3_Area.{u, uE} :=
  RicciFlow.Bamler.Structure.closedRowAttainedAreaOfKernelMass
/-- SK2 node `T3.ClosedRowAttainedAreaOfNormalizedRowsStatement` (no TeX line (T3 child)).
Restates the type of `RicciFlow.Bamler.Structure.closedRowAttainedAreaOfNormalizedRows` over the
`SK` nodes (unconditional). -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_ClosedRowAttainedAreaOfNormalizedRowsStatement
    : SK.T3_ClosedRowAttainedAreaOfNormalizedRowsStatement.{u, uE} :=
  RicciFlow.Bamler.Structure.closedRowAttainedAreaOfNormalizedRows
end RicciFlow.Bamler.Structure
end

-- T3.Selector (proves)
--   from `RicciFlow.Bamler.Structure.ClosedRowAttainedAreaSelector`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.Selector` (label `ClosedRowAttainedAreaSelectorStatement`, no TeX line (T3 child)).
Restates the type of `RicciFlow.Bamler.Structure.closedRowAttainedAreaSelector` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_Selector
    : SK.T3_Selector.{u, uE} :=
  RicciFlow.Bamler.Structure.closedRowAttainedAreaSelector
end RicciFlow.Bamler.Structure
end

-- T3.InteriorDerivative (conditional)
--   from `RicciFlow.Bamler.Structure.SliceChartInteriorDerivative`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.InteriorDerivative` (label `SliceChartInteriorDerivativeStatement`, no TeX line (T3
child)). Restates the type of `RicciFlow.Bamler.Structure.sliceChartInteriorDerivative_of_children`
over the `SK` nodes; the child `StdParabolicInteriorModelAt 2` (Lemma 9.15(b), order 2) is not a
ledger node and is kept verbatim. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_InteriorDerivative
    (h2 : _root_.Bamler.StdParabolic.StdParabolicInteriorModelAt.{u, uE} 2) :
    SK.T3_InteriorDerivative.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartInteriorDerivative_of_children h2
end RicciFlow.Bamler.Structure
end

-- T3.GramPointMass (conditional)
--   from `RicciFlow.Bamler.Structure.SliceChartGramPointKernelMass`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.GramPointMass` (label `SliceChartGramPointKernelMassStatement`, no TeX line (T3
child)). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartGramPointKernelMass_of_pointwiseLower` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_GramPointMass
    (hP : SK.T3_SliceChartGramPointKernelPointwiseLowerStatement.{u, uE}) :
    SK.T3_GramPointMass.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramPointKernelMass_of_pointwiseLower hP
end RicciFlow.Bamler.Structure
end

-- Prop17.3 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173FrontierArea`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003). Restates the type of
`RicciFlow.Bamler.Structure.prop173_frontier_area` over the `SK` nodes (the `T3.Area` input of
`SK.edge_Prop17_3` discharged). -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_7
    (hChart : SK.T3_SliceChart.{u, uE})
    (hImp : SK.T3_FactorTenImprovement.{u} E)
    (hCharts : SK.T3_ConeLinkCharts.{u} E)
    (hChords : SK.T3_FloorChords.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_frontier_area hChart hImp hCharts hChords
end RicciFlow.Bamler.Structure
end

-- Cor16.2 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Ledger `Cor16.2` (Corollary after `Prop_eps_reg_codim_2`, TeX line 5872). Restates the type of
`RicciFlow.Bamler.Structure.workingAssumptionTwo_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor16_2
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E) :
    SK.T3_WorkingAssumptionStatement.{u} E 2 :=
  RicciFlow.Bamler.Structure.workingAssumptionTwo_of_children hCodim2
end RicciFlow.Bamler.Structure
end

-- Prop4.37 (proves, partial coverage)
--   from `RicciFlow.Bamler.Structure.NashVariation`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance skI90 : MeasurableSpace M := borel M
private local instance skI91 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop4.37` (label `Prop_NN_variation_bound`), partial coverage: the common-reference
two-sided variation bound (scalar lower bound at time `s`; see the ledger notes). Restates the type
of `RicciFlow.Bamler.Structure.abs_pointedNashEntropy_sub_le` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop4_37
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t₀ t₁ : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt₀ : r ≤ t₀) (hrt₁ : r ≤ t₁)
    (ht₀b : t₀ ≤ b) (ht₁b : t₁ ≤ b) (hn : 0 < Module.finrank ℝ E)
    (Rmin : ℝ) (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (x₀ x₁ : M) :
    letI := (S.family.metric r).toPseudoMetricSpace
    |pointedNashEntropy S.family.metric K s t₀ x₀ -
      pointedNashEntropy S.family.metric K s t₁ x₁| ≤
      Real.sqrt ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin) *
        (ProbabilityMeasure.wassersteinOne
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₀ ht₀b x₀)
          (conjugateKernelProbability S.family.metric K hK
            (has.trans hsr.le) hrt₁ ht₁b x₁)).toReal +
        (Module.finrank ℝ E : ℝ) / 2 * Real.log ((max t₀ t₁ - s) / (r - s)) :=
  RicciFlow.Bamler.Structure.abs_pointedNashEntropy_sub_le S hS hK hg hflow hcarrier has hsr hrt₀
    hrt₁ ht₀b ht₁b hn Rmin hR x₀ x₁
end RicciFlow.Bamler.Structure
end
end

-- Prop6.5 (proves)
--   from `RicciFlow.Bamler.Structure.IntervalExponentialPotentialAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI92 : MeasurableSpace M := borel M
private local instance skI93 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop6.5` (label `Prop_int_ealphaf`, TeX line 2192). Restates the type of
`RicciFlow.Bamler.Structure.integral_exp_kernelPotential_le_on_interval_all_dimensions` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop6_5_2
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {s T α Rmin : ℝ} (hs : s ∈ D.carrier) (hT : T ∈ D.carrier) (hsT : s < T) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / 2)) (hR : ∀ x, Rmin ≤ metricScalarAt (S.base.metric s) x) :
    (∫ x, Real.exp (α * kernelPotential S.base.metric K s T p x)
      ∂conjugateKernelMeasure S.base.metric K T p s) ≤
      Real.exp (((Module.finrank ℝ E : ℝ) - (T - s) * Rmin) * α) :=
  RicciFlow.Bamler.Structure.integral_exp_kernelPotential_le_on_interval_all_dimensions S
    hinterval hregular hflow hK hs hT hsT p hα hR
end RicciFlow.Bamler.Structure
end
end

-- Prop17.1 (conditional)
--   from `RicciFlow.Bamler.Structure.WorkingAssumption`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984). Restates the type of
`RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_workingAssumption_four` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_4
    (hdim : Module.finrank ℝ E = 4) (hW : SK.T3_WorkingAssumptionStatement.{u} E 4) (A : ℝ) :
    SK.Prop17_1.{u} E A :=
  RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_workingAssumption_four hdim hW A
end RicciFlow.Bamler.Structure
end

-- Prop17.1 (conditional)
--   from `RicciFlow.Bamler.Structure.Prop17ConeEngineAssembly`
section
set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984). Restates the type of
`RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_splitConeLimit` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_5
    (hdim : Module.finrank ℝ E = 4)
    (hWA : SK.T3_WorkingAssumptionStatement.{max u uE} E 3)
    (hcone : SK.T3_SplitConeLimitStatement.{max u uE} E 1 2 3) (A : ℝ) :
    SK.Prop17_1.{u} E A :=
  RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_of_splitConeLimit hdim hWA hcone A
end RicciFlow.Bamler.Structure
end

-- Prop17.1 (proves, proof step)
--   from `RicciFlow.Bamler.Structure.Prop17SplitConeAreaOne`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
namespace RicciFlow.Bamler.Structure
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984), proof step only (TeX lines
6038–6043, one-sided form): unit Gaussian cone mass bounds the link area. It does not prove
`SK.Prop17_1`. Restates the type of `RicciFlow.Bamler.Structure.area_le_of_split_cone_mass_one`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop17_1 {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [SFinite μ] {W τ : ℝ} (hτ : 0 < τ)
    (hmass : (((μ.prod (volume.prod volume)).withDensity
        fun p : X × ℝ × EuclideanSpace ℝ (Fin 1) =>
          ENNReal.ofReal (splitConeDensity 2 1 W τ p.2.1 p.2.2)).restrict
            {p | 0 < p.2.1}) univ ≤ 1) :
    μ univ ≤ ENNReal.ofReal (Real.exp W * (4 * Real.pi)) :=
  RicciFlow.Bamler.Structure.area_le_of_split_cone_mass_one μ hτ hmass
end RicciFlow.Bamler.Structure
end
end

-- Prop17.1 (conditional, receiver form)
--   from `RicciFlow.Checks.ClaudeC.ConeEngineApplication005`
section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy
/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984), receiver form. Restates the type
of `RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_splitConeLimit` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_BamlerUnitSplitStatic
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (hWA : SK.T3_WorkingAssumptionStatement.{max u uE} E 3)
    (hcone : SK.T3_SplitConeLimitStatement.{max u uE} E 1 2 3) :
    SK.Prop17_1_BamlerUnitSplitStatic E N :=
  RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_splitConeLimit hWA hcone
end RicciFlow.VolumeDichotomy
end

/-! ## Revision SK3 additions (appended; SK1 and SK2 declarations above are unchanged) -/

-- SK3: reductions and proofs stated over Props (Lanes A, B, C)
section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u uE uN
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ledger `T3.FloorChords` (no TeX line (T3 child)). Restates the type of
`RicciFlow.Bamler.Structure.twoSplitConeFloorChords` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_FloorChords :
    SK.T3_FloorChords.{u} E :=
  RicciFlow.Bamler.Structure.twoSplitConeFloorChords

/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003), frontier over
three inputs. Restates the type of `RicciFlow.Bamler.Structure.prop173_frontier_three` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_frontier_three
    (hChart : SK.T3_SliceChart.{u, uE})
    (hImp : SK.T3_FactorTenImprovement.{u} E)
    (hCharts : SK.T3_ConeLinkCharts.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_frontier_three hChart hImp hCharts

/-- Ledger `Prop16.1` (label `Prop_eps_reg_codim_2`, TeX line 5862), canonical frame.
Restates the type of `RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_of_children` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_canonical {n : ℕ}
    (hScale : SK.T3_CodimTwoScaleNormalization.{u} n)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} n)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} n) :
    SK.Prop16_1_Canonical.{u} n :=
  RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_of_children hScale hStatic hCone

/-- Ledger `Cor16.2` (label `Cor_working_ass_2`), canonical frame. Restates the type of
`RicciFlow.Bamler.Structure.canonicalSplittingRegularity_two_of_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor16_2_canonical {n : ℕ}
    (hScale : SK.T3_CodimTwoScaleNormalization.{u} n)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} n)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} n) :
    SK.Aspt15_6.{u} n 2 :=
  RicciFlow.Bamler.Structure.canonicalSplittingRegularity_two_of_children hScale hStatic hCone

/-- Ledger `T3.CodimTwoScaleNormalization`. Restates the type of
`RicciFlow.Bamler.Structure.codimTwoScaleNormalization` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoScaleNormalization (n : ℕ) :
    SK.T3_CodimTwoScaleNormalization.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoScaleNormalization n

/-- Ledger `T3.CodimTwoAlmostStatic` (`Cl_eps_static`, TeX line 5900). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoAlmostStatic_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoAlmostStatic {n : ℕ}
    (hFlat : SK.T3_CodimTwoFlatLimitScalar.{u} n) :
    SK.T3_CodimTwoAlmostStatic.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoAlmostStatic_of_children hFlat

/-- Ledger `T3.CodimTwoStaticConeContradiction` (TeX lines 5915–5976). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoStaticConeContradiction_of_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoStaticConeContradiction {n : ℕ}
    (hSelf : SK.T3_CodimTwoSelfsimilarRescaling.{u} n)
    (hCone : SK.T3_CodimTwoConeSliceLimit.{u} n)
    (hDeg : SK.T3_CodimTwoHalfSpaceDegree.{u} n) :
    SK.T3_CodimTwoStaticConeContradiction.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoStaticConeContradiction_of_children hSelf hCone hDeg

/-- Ledger `Prop16.1`, receiver frame. Restates the type of
`RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_of_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_closedPastThreeSplitUnit
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hB : SK.T3_PoleRicciFlowExtension.{u} E)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.Prop16_1_ClosedPastThreeSplitUnit E N :=
  RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_of_children hTransport hB
    hStatic hCone

/-- Ledger `Prop16.1`, receiver frame with the canonical model `ℝ⁴`. Restates the type of
`RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_euclidean_of_children` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_closedPastThreeSplitUnit_euclidean
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ N] [T2Space N]
    (hB : SK.T3_PoleRicciFlowExtension.{u} (EuclideanSpace ℝ (Fin 4)))
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.Prop16_1_ClosedPastThreeSplitUnit (EuclideanSpace ℝ (Fin 4)) N :=
  RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_euclidean_of_children hB
    hStatic hCone

/-- Ledger `T3.EpsRegCodimTwoDomainStatement` (`Prop_eps_reg_codim_2`, closed unit sources).
Restates the type of `RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_children` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_EpsRegCodimTwoDomain
    (hdim : Module.finrank ℝ E = 4)
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hB : SK.T3_PoleRicciFlowExtension.{u} E)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.T3_EpsRegCodimTwoDomainStatement.{u} E :=
  RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_children hdim hTransport hB hStatic hCone

/-- Ledger `Cor16.2` on closed unit sources (working assumption at `Δ = 2`). Restates the type
of `RicciFlow.Bamler.Structure.workingAssumptionTwo_of_codimTwo_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor16_2_codimTwoChildren
    (hdim : Module.finrank ℝ E = 4)
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hB : SK.T3_PoleRicciFlowExtension.{u} E)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.T3_WorkingAssumptionStatement.{u} E 2 :=
  RicciFlow.Bamler.Structure.workingAssumptionTwo_of_codimTwo_children hdim hTransport hB
    hStatic hCone

/-- Ledger `Prop16.1`, receiver frame, without the pole-extension child (`aeeec6e58`). Restates
the type of `RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_of_children'` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_closedPastThreeSplitUnit_noExt
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.Prop16_1_ClosedPastThreeSplitUnit E N :=
  RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_of_children' hTransport
    hStatic hCone

/-- Ledger `Prop16.1`, receiver frame with the canonical model `ℝ⁴`, without the pole child.
Restates the type of
`RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_euclidean_of_children'` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_closedPastThreeSplitUnit_euclidean_noExt
    {N : Type u} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) N]
    [IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin 4)) ∞ N] [T2Space N]
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.Prop16_1_ClosedPastThreeSplitUnit (EuclideanSpace ℝ (Fin 4)) N :=
  RicciFlow.Bamler.Structure.closedPastThreeSplitUnitRegularity_euclidean_of_children' hStatic
    hCone

/-- Ledger `T3.EpsRegCodimTwoDomainStatement`, without the pole child. Restates the type of
`RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_children'` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_EpsRegCodimTwoDomain_noExt
    (hdim : Module.finrank ℝ E = 4)
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.T3_EpsRegCodimTwoDomainStatement.{u} E :=
  RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_of_children' hdim hTransport hStatic hCone

/-- Ledger `Cor16.2` on closed unit sources, without the pole child. Restates the type of
`RicciFlow.Bamler.Structure.workingAssumptionTwo_of_codimTwo_children'` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor16_2_codimTwoChildren_noExt
    (hdim : Module.finrank ℝ E = 4)
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hStatic : SK.T3_CodimTwoAlmostStatic.{u} 4)
    (hCone : SK.T3_CodimTwoStaticConeContradiction.{u} 4) :
    SK.T3_WorkingAssumptionStatement.{u} E 2 :=
  RicciFlow.Bamler.Structure.workingAssumptionTwo_of_codimTwo_children' hdim hTransport hStatic
    hCone

/-- Working assumption at `Δ = 3` from Prop 17.3 and `Prop_eps_reg_codim_2` (TeX line 6034).
Restates the type of `RicciFlow.Bamler.Structure.workingAssumptionThree_of_prop173` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Aspt15_6_three
    (hdim : Module.finrank ℝ E = 4) (h : SK.Prop17_3.{u} E)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E) :
    SK.T3_WorkingAssumptionStatement.{u} E 3 :=
  RicciFlow.Bamler.Structure.workingAssumptionThree_of_prop173 hdim h hCodim2

/-- Working assumption at `Δ = 3` from the every-scale two-split bound (TeX line 6034).
Restates the type of
`RicciFlow.Bamler.Structure.workingAssumptionThree_of_allScales_of_codimTwo` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Aspt15_6_three_allScales
    (hdim : Module.finrank ℝ E = 4)
    (h17 : ∀ A : ℝ, SK.T3_TwoSplitStaticRadiusBoundAllScales.{u} E A)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E) :
    SK.T3_WorkingAssumptionStatement.{u} E 3 :=
  RicciFlow.Bamler.Structure.workingAssumptionThree_of_allScales_of_codimTwo hdim h17 hCodim2

/-- Ledger `Prop17.1` (label `Prop_reg_codim_4`, TeX line 5984) from its two inputs. Restates
the type of `RicciFlow.Bamler.Structure.prop171_of_allScales_of_codimTwo` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_allScales
    (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hOne : ∀ A : ℝ, SK.T3_OneSplitStaticRadiusBoundAllScales.{u} E A) :
    SK.Prop17_1_Statement.{u} E :=
  RicciFlow.Bamler.Structure.prop171_of_allScales_of_codimTwo hdim hCodim2 hOne

/-- Ledger `Prop17.1`, unit-to-every-scale transfer. Restates the type of
`RicciFlow.Bamler.Structure.oneSplitStaticRadiusBoundAllScales_of_unit` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_OneSplitStaticRadiusBoundAllScales
    [NeZero (Module.finrank ℝ E)]
    (h : ∀ A : ℝ, SK.Prop17_1.{u} E A) (A : ℝ) :
    SK.T3_OneSplitStaticRadiusBoundAllScales.{u} E A :=
  RicciFlow.Bamler.Structure.oneSplitStaticRadiusBoundAllScales_of_unit h A

/-- Ledger `Prop17.1` from the unit one-coordinate static bound. Restates the type of
`RicciFlow.Bamler.Structure.prop171_of_unit` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_unit
    (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (h : ∀ A : ℝ, SK.Prop17_1.{u} E A) : SK.Prop17_1_Statement.{u} E :=
  RicciFlow.Bamler.Structure.prop171_of_unit hdim hCodim2 h

/-- Ledger `Prop17.1` from the oriented cone-chart producer. Restates the type of
`RicciFlow.Bamler.Structure.prop171_of_oriented_cone_charts_production` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_coneCharts
    (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hcharts : SK.T3_ConeChartsProduction.{max u uE} E) :
    SK.Prop17_1_Statement.{u} E :=
  RicciFlow.Bamler.Structure.prop171_of_oriented_cone_charts_production hdim hCodim2 hcharts

/-- Ledger `Prop17.1`: the unit bound at every budget is equivalent to Proposition 17.1, given
`Prop_eps_reg_codim_2`. Restates the type of
`RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_iff_prop171` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_iff
    (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E) :
    (∀ A : ℝ, SK.Prop17_1.{u} E A) ↔ SK.Prop17_1_Statement.{u} E :=
  RicciFlow.Bamler.Structure.unitOneSplitStaticRadiusBound_iff_prop171 hdim hCodim2

/-- Ledger `Cor17.2` (label `Cor_working_ass_holds`, TeX line 5996). Restates the type of
`RicciFlow.Bamler.Structure.workingAssumptionFour_of_prop171` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor17_2
    (h : SK.Prop17_1_Statement.{u} E) :
    SK.T3_WorkingAssumptionStatement.{u} E 4 :=
  RicciFlow.Bamler.Structure.workingAssumptionFour_of_prop171 h

/-- Ledger `Cor17.2` from the unit bound. Restates the type of
`RicciFlow.Bamler.Structure.workingAssumptionFour_of_unit` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor17_2_unit
    (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (h : ∀ A : ℝ, SK.Prop17_1.{u} E A) :
    SK.T3_WorkingAssumptionStatement.{u} E 4 :=
  RicciFlow.Bamler.Structure.workingAssumptionFour_of_unit hdim hCodim2 h

/-- Ledger `Cor17.2` from the oriented cone-chart producer. Restates the type of
`RicciFlow.Bamler.Structure.workingAssumptionFour_of_oriented_cone_charts_production` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor17_2_coneCharts
    (hdim : Module.finrank ℝ E = 4)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hcharts : SK.T3_ConeChartsProduction.{max u uE} E) :
    SK.T3_WorkingAssumptionStatement.{u} E 4 :=
  RicciFlow.Bamler.Structure.workingAssumptionFour_of_oriented_cone_charts_production hdim
    hCodim2 hcharts

/-- Ledger `T3.ConeEngine` closed over its children, with `k + Δ = 4` (the frozen
`SK.T3_SplitConeLimitStatement` is over-strong in `Δ`; see `FREEZE.json` SK3). Restates the
type of `RicciFlow.Bamler.Structure.splitConeLimitStatement_of_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_SplitConeLimitStatement {k m Δ : ℕ}
    (hkΔ : k + Δ = 4)
    (hshift : SK.T3_SplitConeLimitTimeShift.{u} E k m Δ)
    (hcone : SK.T3_SplitConeLimitOfPairLimit.{u} E k m Δ) :
    SK.T3_SplitConeLimitStatement.{u} E k m Δ :=
  RicciFlow.Bamler.Structure.splitConeLimitStatement_of_children hkΔ hshift hcone

/-- Ledger `T3.ConeEngine.TimeShift`. Restates the type of
`RicciFlow.Bamler.Structure.splitConeLimitTimeShift` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_SplitConeLimitTimeShift {k m Δ : ℕ} :
    SK.T3_SplitConeLimitTimeShift.{u} E k m Δ :=
  RicciFlow.Bamler.Structure.splitConeLimitTimeShift

/-- Ledger `T3.ConeEngine.AlmostCone`, closed over the revised (row-side) sub-statements.
Restates the type of `RicciFlow.Bamler.Structure.splitConeLimitOfPairLimit_of_rowChildren` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_SplitConeLimitOfPairLimit {k m Δ : ℕ}
    (hmax : SK.T3_RowMaximalStaticSlice.{u} E k Δ)
    (hrad : SK.T3_RadialIdentities.{u} E k)
    (hshell : SK.T3_RowProperShells.{u} E k Δ)
    (hcone : SK.T3_HessianConeStructure.{u} E k m) :
    SK.T3_SplitConeLimitOfPairLimit.{u} E k m Δ :=
  RicciFlow.Bamler.Structure.splitConeLimitOfPairLimit_of_rowChildren hmax hrad hshell hcone

/-- Ledger `T3.FactorTenImprovement` (`Lem_improve_rrm_10`, TeX line 7078). Restates the type
of `RicciFlow.Bamler.Structure.factorTenImprovement_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_FactorTenImprovement
    (hEnt : SK.T3_FactorTenEntropyScale.{u} E) :
    SK.T3_FactorTenImprovement.{u} E :=
  RicciFlow.Bamler.Structure.factorTenImprovement_of_children hEnt

/-- Ledger `T3.GramTimeDerivative`. Restates the type of
`RicciFlow.Bamler.Structure.sliceChartGramTimeDerivative` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_GramTimeDerivative :
    SK.T3_GramTimeDerivative.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramTimeDerivative

/-- Ledger `T3.GramPointOsc`. Restates the type of
`RicciFlow.Bamler.Structure.sliceChartGramPointOscillation_of_window` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_GramPointOsc
    (hW : SK.T3_InteriorDerivativeWindow.{u, uE})
    (hT : SK.T3_GramTimeDerivative.{u, uE}) :
    SK.T3_GramPointOsc.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramPointOscillation_of_window hW hT

/-- Ledger `T3.UniformChart`. Restates the type of
`RicciFlow.Bamler.Structure.sliceChartUniformChart_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_UniformChart
    (hR : SK.T3_UniformChartRiemannian.{u, uE}) :
    SK.T3_UniformChart.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartUniformChart_of_children hR

/-- Ledger `T3.GramPointKernelLower` (local Gaussian kernel lower bound). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartGramPointKernelPointwiseLower` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_GramPointKernelLower :
    SK.T3_SliceChartGramPointKernelPointwiseLowerStatement.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramPointKernelPointwiseLower

/-- Ledger `T3.GramPointMass`. Restates the type of
`RicciFlow.Bamler.Structure.sliceChartGramPointKernelMass` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_GramPointMass :
    SK.T3_GramPointMass.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramPointKernelMass

/-- Ledger `T3.GramPoint` over Lemma 9.15(b) at orders two and three. Restates the type of
`RicciFlow.Bamler.Structure.sliceChartGramPoint_of_interiorModel` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_GramPoint_interiorModel
    (h2 : _root_.Bamler.StdParabolic.StdParabolicInteriorModelAt.{u, uE} 2)
    (h3 : _root_.Bamler.StdParabolic.StdParabolicInteriorModelAt.{u, uE} 3) :
    SK.T3_GramPoint.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartGramPoint_of_interiorModel h2 h3

/-- Ledger `T3.SelectorRows`. Restates the type of
`RicciFlow.Bamler.Structure.closedRowAttainedAreaSelectorRows` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_SelectorRows :
    SK.T3_SelectorRows.{u, uE} :=
  RicciFlow.Bamler.Structure.closedRowAttainedAreaSelectorRows

/-- Ledger `Lem12.4` (label `Lem_almost_linear_Gaussian`). The source display
`eq_nabtdy_m_1` fails off `{|y| ≤ Z}`; the Lean proof uses the corrected bound
`|∇ỹ|² ≤ 1 + ||∇y|² - 1|`. Restates the type of `RicciFlow.Bamler.Structure.lem124` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem12_4.{vE, vH, vM} :
    SK.Lem12_4.{vE, vH, vM} :=
  RicciFlow.Bamler.Structure.lem124

end RicciFlow.Bamler.Structure
end

-- SK3: receiver applications 006 and 008 (h17 slot, NOT discharged)
--   from `RicciFlow.Checks.ClaudeC.ConeEngineApplication006` and `...008`
section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy
/-- Ledger `Prop17.1` receiver form (`T3.ReceiverApplication`, application 006). Restates the
type of `RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_prop173_coneChildren` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_BamlerUnitSplitStatic_006
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : SK.Prop17_3.{max u uE} E)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{max u uE} E)
    (hshift : SK.T3_SplitConeLimitTimeShift.{max u uE} E 1 2 3)
    (hcone : SK.T3_SplitConeLimitOfPairLimit.{max u uE} E 1 2 3) :
    SK.Prop17_1_BamlerUnitSplitStatic E N :=
  RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_prop173_coneChildren h173 hCodim2
    hshift hcone

/-- Ledger `Prop17.1` receiver form (`T3.ReceiverApplication`, application 008, row-side
almost-cone steps). Restates the type of
`RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_prop173_rowAlmostConeSteps` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_BamlerUnitSplitStatic_008
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : SK.Prop17_3.{max u uE} E)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{max u uE} E)
    (hmax : SK.T3_RowMaximalStaticSlice.{max u uE} E 1 3)
    (hrad : SK.T3_RadialIdentities.{max u uE} E 1)
    (hshell : SK.T3_RowProperShells.{max u uE} E 1 3)
    (hcone : SK.T3_HessianConeStructure.{max u uE} E 1 2) :
    SK.Prop17_1_BamlerUnitSplitStatic E N :=
  RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_prop173_rowAlmostConeSteps h173
    hCodim2 hmax hrad hshell hcone
end RicciFlow.VolumeDichotomy
end

-- SK3: Prop7.9 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalAlmostScalarMonotonicityAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI3a : MeasurableSpace M := borel M
private local instance skI3b : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop7.9` (one-sided scalar expectation comparison, all dimensions). Restates the
type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon_on_interval_all_dimensions`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_9_2
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y t₁ t₂ : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε)
    (hsmall : δ ≤ scalarAlmostMonotonicityThreshold (Module.finrank ℝ E) Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p)
    (ht₁ : t₁ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r))
    (ht₂ : t₂ ∈ Icc (splittingStart T ε r) (splittingEnd T ε r)) (horder : t₁ ≤ t₂) :
    (∫ x, (T - t₁) * metricScalarAt (S.family.metric t₁) x
      ∂conjugateKernelMeasure S.family.metric K T p t₁) ≤
    (∫ x, (T - t₂) * metricScalarAt (S.family.metric t₂) x
      ∂conjugateKernelMeasure S.family.metric K T p t₂) + ε :=
  IsAlmostSelfsimilar.integral_tau_scalar_le_add_epsilon_on_interval_all_dimensions
    hinterval hregular hflow hK h hε hsmall hanchor ht₁ ht₂ horder
end RicciFlow.Bamler.Structure
end
end

-- SK3: Lem7.10 (proves, port)
--   from `RicciFlow.Bamler.Structure.ScalarSolitonL1Psi`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI3c : MeasurableSpace M := borel M
private local instance skI3d : BorelSpace M := ⟨rfl⟩
/-- Ledger `Lem7.10` (scalar defect under the printed `Ψ` convention). Restates the type of
`RicciFlow.Bamler.Structure.integral_abs_scalar_defect_le_psi_on_interval` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem7_10
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T τ₀ Y W δ : ℝ} (hτ₀ : 0 < τ₀)
    (hslab : Icc (T - τ₀) T ⊆ D.carrier) (p : M)
    (hδ : 0 < δ) (hW : W ∈ Icc (-Y) 0)
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - τ₀) T p)
    (hnear : ∀ τ ∈ Icc (δ * τ₀) τ₀,
      |densityWEntropy (S.base.metric (T - τ)) τ (fun x => K p T x (T - τ)) - W| ≤ δ) :
    ENNReal.ofReal (∫ x, |perelmanDifferentialBracket (S.base.metric (T - τ₀)) τ₀
      (kernelPotential S.base.metric K (T - τ₀) T p) x - W|
      ∂conjugateKernelMeasure S.base.metric K T p (T - τ₀)) ≤
        scalarSolitonL1Psi (Module.finrank ℝ E) Y δ :=
  RicciFlow.Bamler.Structure.integral_abs_scalar_defect_le_psi_on_interval S hinterval hregular
    hflow hK hτ₀ hslab p hδ hW hN hnear
end RicciFlow.Bamler.Structure
end
end

-- SK3: T3.ConeEngine.FLimit (proves)
--   from `RicciFlow.Bamler.Structure.ConeLimitRowCompactness`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology NNReal
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
/-- Ledger `T3.ConeEngine.FLimit` (row adapter, `ofConjugateHeatFlowSupport` alignment and
`𝔽`-limit of kernel-slab pairs). Restates the type of
`RicciFlow.Bamler.Structure.exists_kernelSlabPair_limit` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_ConeEngine_FLimit
    (X : ℕ → ClosedUnitRicciSource.{u} E) (h : ∀ i, (X i).HasRegularKernelSlab)
    (htime : ∀ i, (X i).time = 0)
    (hstart : Tendsto (fun i => (X i).kernelStart) atTop atBot) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iic (0 : ℝ),
          R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
        R.HasSingletonSlice 0 ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (varyingFamily
              (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
              (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R o).flow) (Iic (0 : ℝ)),
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
          ConvergesWithinOnCompacts (varyingFamily
              (I := fun n => Icc (X (φ n)).kernelStart (X (φ n)).time)
              (fun n => (X (φ n)).kernelSlabPair (h (φ n))) R) C ∅ :=
  RicciFlow.Bamler.Structure.exists_kernelSlabPair_limit X h htime hstart
end RicciFlow.Bamler.Structure
end
end

/-! ## Revision SK4 additions (appended; SK1, SK2 and SK3 declarations above are unchanged) -/
-- SK4: reductions and proofs stated over Props (Lanes A, B, C)
section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ledger `T3.CodimTwoSelfsimilarRescaling` (proved, 9b610dfc9). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoSelfsimilarRescaling` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoSelfsimilarRescaling
    (n : ℕ) :
    SK.T3_CodimTwoSelfsimilarRescaling.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoSelfsimilarRescaling n

/-- Ledger `Prop16.1`, canonical frame, current frontier (dffe91885; selfsimilar rescaling
discharged). Restates the type of `RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_frontier`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_canonical_frontier
    {n : ℕ}
    (hFlat : SK.T3_CodimTwoFlatLimitScalar.{u} n)
    (hConeLim : SK.T3_CodimTwoConeSliceLimit.{u} n)
    (hDeg : SK.T3_CodimTwoHalfSpaceDegree.{u} n) :
    SK.Prop16_1_Canonical.{u} n :=
  RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_frontier hFlat hConeLim hDeg

/-- Ledger `T3.EpsRegCodimTwoDomain` (`Prop_eps_reg_codim_2` on closed unit sources), current
frontier (dffe91885). Restates the type of
`RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontier` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_EpsRegCodimTwoDomain_frontier
    (hdim : Module.finrank ℝ E = 4)
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hFlat : SK.T3_CodimTwoFlatLimitScalar.{u} 4)
    (hConeLim : SK.T3_CodimTwoConeSliceLimit.{u} 4)
    (hDeg : SK.T3_CodimTwoHalfSpaceDegree.{u} 4) :
    SK.T3_EpsRegCodimTwoDomainStatement.{u} E :=
  RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontier hdim hTransport hFlat hConeLim hDeg

/-- Ledger `Cor16.2` (working assumption at `Δ = 2`), current frontier (dffe91885). Restates the
type of `RicciFlow.Bamler.Structure.workingAssumptionTwo_frontier` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor16_2_frontier
    (hdim : Module.finrank ℝ E = 4)
    (hTransport : SK.T3_CodimTwoModelTransport.{u} E 4)
    (hFlat : SK.T3_CodimTwoFlatLimitScalar.{u} 4)
    (hConeLim : SK.T3_CodimTwoConeSliceLimit.{u} 4)
    (hDeg : SK.T3_CodimTwoHalfSpaceDegree.{u} 4) :
    SK.T3_WorkingAssumptionStatement.{u} E 2 :=
  RicciFlow.Bamler.Structure.workingAssumptionTwo_frontier hdim hTransport hFlat hConeLim hDeg

/-- Ledger `T3.FactorTenEntropyScaleUnit` (TeX line 7150 at `r = 1`) from the centred static entropy
limit (fb5079ea5). Restates the type of
`RicciFlow.Bamler.Structure.factorTenEntropyScaleUnit_of_centredLimit` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_FactorTenEntropyScaleUnit
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : SK.T3_CentredSplitStaticEntropyLimit.{u} E) :
    SK.T3_FactorTenEntropyScaleUnit.{u} E :=
  RicciFlow.Bamler.Structure.factorTenEntropyScaleUnit_of_centredLimit hCodim2 hLim

/-- Ledger `T3.FactorTenEntropyScale` over the rescaling child and the centred limit (fb5079ea5).
Restates the type of `RicciFlow.Bamler.Structure.factorTenEntropyScale_of_centredLimit` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_FactorTenEntropyScale_centred
    (hScale : SK.T3_FactorTenEntropyScaleScaling.{u} E)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : SK.T3_CentredSplitStaticEntropyLimit.{u} E) :
    SK.T3_FactorTenEntropyScale.{u} E :=
  RicciFlow.Bamler.Structure.factorTenEntropyScale_of_centredLimit hScale hCodim2 hLim

/-- Ledger `T3.FactorTenImprovement` (`Lem_improve_rrm_10`) over the rescaling child and the centred
limit (fb5079ea5). Restates the type of
`RicciFlow.Bamler.Structure.factorTenImprovement_of_centredLimit` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_FactorTenImprovement_centred
    (hScale : SK.T3_FactorTenEntropyScaleScaling.{u} E)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : SK.T3_CentredSplitStaticEntropyLimit.{u} E) :
    SK.T3_FactorTenImprovement.{u} E :=
  RicciFlow.Bamler.Structure.factorTenImprovement_of_centredLimit hScale hCodim2 hLim

/-- Ledger `Prop17.3` (label `Prop_eps_reg_codim_4_weaker`, TeX line 6003), centred frontier
(fb5079ea5). Restates the type of `RicciFlow.Bamler.Structure.prop173_frontier_centred` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_frontier_centred
    (hChart : SK.T3_SliceChart.{u, uE})
    (hScale : SK.T3_FactorTenEntropyScaleScaling.{u} E)
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : SK.T3_CentredSplitStaticEntropyLimit.{u} E)
    (hCharts : SK.T3_ConeLinkCharts.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_frontier_centred hChart hScale hCodim2 hLim hCharts

/-- Ledger `T3.ConeEngine.RadialIdentities` over three open limit children (265179754). Restates the
type of `RicciFlow.Bamler.Structure.radialIdentities_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RadialIdentities
    {k : ℕ}
    (hH : SK.T3_RadialHessianLimit.{u} E k)
    (hE : SK.T3_RadialEnergyTest.{u} E k)
    (hP : SK.T3_RadialPairingTest.{u} E k) :
    SK.T3_RadialIdentities.{u} E k :=
  RicciFlow.Bamler.Structure.radialIdentities_of_children hH hE hP

/-- Ledger `T3.ConeEngine.CoordinateUnitGradient` (proved from the local splitting, 265179754).
Restates the type of `RicciFlow.Bamler.Structure.coordinateUnitGradient` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CoordinateUnitGradient
    {k : ℕ} :
    SK.T3_CoordinateUnitGradient.{u} E k :=
  RicciFlow.Bamler.Structure.coordinateUnitGradient

/-- Ledger `T3.ConeEngine.HessianConeStructure` over four open children (7877d72f8). Restates the
type of `RicciFlow.Bamler.Structure.hessianConeStructure_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_HessianConeStructure
    {k m : ℕ}
    (hchart : SK.T3_HessianConeChart.{u} E k m)
    (hein : SK.T3_ConeLinkEinstein.{u} E k m)
    (hmeas : SK.T3_ConeMeasure.{u} E k m)
    (hor : SK.T3_ConeLinkOrientation.{u} E k m) :
    SK.T3_HessianConeStructure.{u} E k m :=
  RicciFlow.Bamler.Structure.hessianConeStructure_of_children hchart hein hmeas hor

/-- Ledger `T3.SliceChartNormalChart` (proved, 016824871). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartNormalChart` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_SliceChartNormalChart :
    SK.T3_SliceChartNormalChart.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartNormalChart

/-- Ledger `T3.UniformChartRiemannian` over the normal chart and the normal-coordinate oscillation
(016824871). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartUniformChartRiemannian_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_UniformChartRiemannian_children
    (hC : SK.T3_SliceChartNormalChart.{u, uE})
    (hO : SK.T3_SliceChartNormalOscillation.{u, uE}) :
    SK.T3_UniformChartRiemannian.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartUniformChartRiemannian_of_children hC hO

/-- Ledger `T3.UniformChartRiemannian` over its only open child, the normal-coordinate oscillation
(016824871). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartUniformChartRiemannian_of_oscillation` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_UniformChartRiemannian_oscillation
    (hO : SK.T3_SliceChartNormalOscillation.{u, uE}) :
    SK.T3_UniformChartRiemannian.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartUniformChartRiemannian_of_oscillation hO

end RicciFlow.Bamler.Structure
end

-- SK4: cone-limit helpers (Lane C)
--   from `RicciFlow.Bamler.Structure.ConeLimitRadialIdentities` and `...ConeLimitHessianCone`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal BigOperators
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ledger `T3.ConeEngine.RadialIdentities` helper: positive Gaussian density detects zeros (proved,
265179754). Restates the type of
`RicciFlow.Bamler.Structure.SplitStaticLimit.eq_zero_of_gaussian_tests` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_SplitStaticLimit_eq_zero_of_gaussian_tests
    {k : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ}
    (L : SplitStaticLimit k X y t)
    {D : L.Limit → ℝ}
    (hD : Continuous D)
    (h0 : ∀ x, 0 ≤ D x)
    (htest : ∀ h : CompactlySupportedContinuousMap L.Limit ℝ, 0 ≤ h → (∀ x, h x ≤ 1) →
      ∫ x, h x * D x ∂L.gaussianMeasure = 0)
    (x : L.Limit) :
    D x = 0 :=
  RicciFlow.Bamler.Structure.SplitStaticLimit.eq_zero_of_gaussian_tests L hD h0 htest x

/-- Ledger `T3.ConeEngine.HessianConeStructure` helper: link curvature in link dimension at most one
(proved, 7877d72f8). Restates the type of
`RicciFlow.Bamler.Structure.HessianConeChart.link_curvature_of_le_one` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_HessianConeChart_link_curvature_of_le_one
    {k m : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ}
    {L : SplitStaticLimit k X y t}
    (P : HessianConeChart.{u} k m L)
    (hm : m ≤ 1)
    (x : P.Link)
    (V W : TangentSpace (𝓡 m) x) :
    metricRm04StandardAt P.linkMetric x V W W V =
      P.linkMetric.inner x V V * P.linkMetric.inner x W W -
        P.linkMetric.inner x V W * P.linkMetric.inner x V W :=
  RicciFlow.Bamler.Structure.HessianConeChart.link_curvature_of_le_one P hm x V W

/-- Ledger `T3.ConeEngine.HessianConeStructure` helper: scalar curvature of an Einstein link
(proved, 7877d72f8). Restates the type of
`RicciFlow.Bamler.Structure.HessianConeChart.scalar_of_einstein` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_HessianConeChart_scalar_of_einstein
    {k m : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ}
    {L : SplitStaticLimit k X y t}
    (P : HessianConeChart.{u} k m L)
    (x : P.Link)
    (hE : metricRicciAt P.linkMetric x = ((m : ℝ) - 1) • metricTensor0S P.linkMetric x) :
    metricScalarAt P.linkMetric x = ((m : ℝ) - 1) * m :=
  RicciFlow.Bamler.Structure.HessianConeChart.scalar_of_einstein P x hE

/-- Ledger `T3.ConeEngine.HessianConeStructure`: link curvature one from the Einstein child
(7877d72f8). Restates the type of
`RicciFlow.Bamler.Structure.HessianConeChart.link_curvature_of_einstein` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_HessianConeChart_link_curvature_of_einstein
    {k m : ℕ}
    {X : ℕ → ClosedUnitRicciSource.{u} E}
    {y : ∀ i, Fin k → ℝ → (X i).data.M → ℝ}
    {t : ℕ → ℝ}
    {L : SplitStaticLimit k X y t}
    (hein : SK.T3_ConeLinkEinstein.{u} E k m)
    (hmk : m + k = 3)
    (P : HessianConeChart.{u} k m L)
    (x : P.Link)
    (V W : TangentSpace (𝓡 m) x) :
    metricRm04StandardAt P.linkMetric x V W W V =
      P.linkMetric.inner x V V * P.linkMetric.inner x W W -
        P.linkMetric.inner x V W * P.linkMetric.inner x V W :=
  RicciFlow.Bamler.Structure.HessianConeChart.link_curvature_of_einstein hein hmk P x V W

end RicciFlow.Bamler.Structure
end
end

-- SK4: hardened cone-slice structure (Lane A, 4be3ae979)
--   from `RicciFlow.Bamler.Structure.CodimTwoStaticCone`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal Topology
universe u
namespace RicciFlow.Bamler.Structure
/-- Ledger `T3.CodimTwoConeSliceLimit`: the hardened structure field
`CodimTwoConeSlice.chart_smooth` (4be3ae979). Restates the type of
`RicciFlow.Bamler.Structure.CodimTwoConeSlice.chart_smooth` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoConeSlice_chart_smooth
    {n : ℕ}
    {Y : ℝ}
    {X : ℕ → CodimTwoBadRow.{u} n Y}
    {y : ∀ i, Fin (codimTwoSplitDim n) → ℝ → (X i).M → ℝ}
    (P : CodimTwoConeSlice X y)
    (i : ℕ)
    (a : P.Link) :
    ContMDiffOn 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (codimTwoSplitDim n)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (P.chart i a) {z | 0 < z.1} :=
  RicciFlow.Bamler.Structure.CodimTwoConeSlice.chart_smooth P i a
end RicciFlow.Bamler.Structure
end
end

-- SK4: Prop7.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalSelfsimilarAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI4a : MeasurableSpace M := borel M
private local instance skI4b : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop7.1` (small Nash drop gives almost selfsimilarity, all dimensions, original
interval; port d69401746). Restates the type of (in `RicciFlow.Bamler.Structure`)
`isAlmostSelfsimilar_of_nash_drop_on_interval_all_dimensions` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_1_2
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y : ℝ} (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hslab : Icc (splittingStart T δ r) T ⊆ D.carrier)
    (hsmall : δ ≤ nashSelfsimilarThreshold (Module.finrank ℝ E) Y ε) (p : M)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hdrop : pointedNashEntropy S.base.metric K (T - δ * r ^ 2) T p - δ ≤
      pointedNashEntropy S.base.metric K (T - δ⁻¹ * r ^ 2) T p) :
    IsAlmostSelfsimilar S K T ε r p :=
  isAlmostSelfsimilar_of_nash_drop_on_interval_all_dimensions S hinterval hregular hflow hK hδ hε hr
    hslab hsmall p hanchor hdrop
end RicciFlow.Bamler.Structure
end
end

-- SK4: Prop7.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalSelfsimilarAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI4c : MeasurableSpace M := borel M
private local instance skI4d : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop7.1` (entropy oscillation on the inner band, all dimensions; port d69401746).
Restates the type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_on_interval_all_dimensions` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_1_3
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε) (hsmall : δ ≤ selfsimilarEntropyThreshold Y ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    {τ₀ τ₁ : ℝ} (hτ₀ : τ₀ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2))
    (hτ₁ : τ₁ ∈ Icc (ε * r ^ 2) (ε⁻¹ * r ^ 2)) :
    |pointedNashEntropy S.base.metric K (T - τ₀) T p -
      pointedNashEntropy S.base.metric K (T - τ₁) T p| ≤ ε :=
  IsAlmostSelfsimilar.pointedNashEntropy_oscillation_le_on_interval_all_dimensions hinterval
    hregular hflow hK h hε hsmall hanchor hτ₀ hτ₁
end RicciFlow.Bamler.Structure
end
end

-- SK4: Prop7.3 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalAlmostSolitonIdentitiesPositiveTolerance`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI4e : MeasurableSpace M := borel M
private local instance skI4f : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop7.3` (five weighted almost-soliton identities, every positive tolerance, original
interval; port d69401746). Restates the type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.almost_soliton_identities_on_interval_of_pos` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_3
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D}
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T δ ε r α Y : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hε : 0 < ε)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.family.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x -
        normGradSqFun (S.family.metric t) (f t) x + metricScalarAt (S.family.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε :=
  IsAlmostSelfsimilar.almost_soliton_identities_on_interval_of_pos hinterval hregular hflow hK h hε
    hsmall hα hanchor
end RicciFlow.Bamler.Structure
end
end

-- SK4: Prop7.3 (proves, port)
--   from `RicciFlow.Bamler.Structure.AlmostSolitonIdentities`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance skI4g : MeasurableSpace M := borel M
private local instance skI4h : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop7.3` (five weighted almost-soliton identities, `0 < ε < 1`; port d69401746).
Restates the type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.almost_soliton_identities` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop7_3_2
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T δ ε r α Y : ℝ} {p : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hS : IsSolutionOn S)
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsmall : δ ≤ almostSolitonIdentitiesThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.family.metric K (T - r ^ 2) T p) :
    let f := fun t => kernelPotential S.family.metric K t T p
    let W := pointedNashEntropy S.family.metric K (T - r ^ 2) T p
    let band := Icc (splittingStart T ε r) (splittingEnd T ε r)
    (∫ t in band, ∫ x, (T - t) * kernelSolitonDefectSq S.family.metric K t T p x *
      Real.exp (α * f t x) ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |(T - t) * (-normGradSqFun (S.family.metric t) (f t) x +
        laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x) +
          f t x - (Module.finrank ℝ E : ℝ) / 2 - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |deriv (fun s => (T - s) * f s x) t -
        sliceLaplacian S.family.metric t (fun y => (T - t) * f t y) x +
          (Module.finrank ℝ E : ℝ) / 2 + W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    (r⁻¹ ^ 2 * (∫ t in band, ∫ x,
      |-(T - t) * (normGradSqFun (S.family.metric t) (f t) x +
        metricScalarAt (S.family.metric t) x) + f t x - W| * Real.exp (α * f t x)
          ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε) ∧
    ∀ t ∈ band, (∫ x,
      |(T - t) * (2 * laplacian (LeviCivita (S.family.metric t)) (S.family.metric t) (f t) x -
        normGradSqFun (S.family.metric t) (f t) x + metricScalarAt (S.family.metric t) x) +
          f t x - (Module.finrank ℝ E : ℝ) - W| * Real.exp (α * f t x)
            ∂conjugateKernelMeasure S.family.metric K T p t) ≤ ε :=
  IsAlmostSelfsimilar.almost_soliton_identities h hS hK hg ha hTb hflow hcarrier hε hsmall hα
    hanchor
end RicciFlow.Bamler.Structure
end
end

-- SK4: Prop8.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalWeightedComparisonAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI4i : MeasurableSpace M := borel M
private local instance skI4j : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop8.1` (weighted kernel measure comparison, all dimensions; port d69401746). Restates
the type of (in `RicciFlow.Bamler.Structure`)
`weighted_kernel_measure_comparison_bound_on_interval_all_dimensions` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop8_1
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A : ℝ≥0) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s r t₀ t₁ : ℝ} (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (hslab : Icc s (max t₀ t₁) ⊆ J.carrier) (x₀ x₁ : M)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y)
    (hL0 : t₀ - r ≤ (D : ℝ) ^ 2 * (r - s))
    (hL1 : t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
      (α₀ - α₁) / (1 - α₀) * (r - s)) :
    let hKslab := hK s (max t₀ t₁) (hsr.trans_le (ht₀.trans (le_max_left _ _))) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₀ (le_max_left _ _) x₀)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₁ (le_max_right _ _) x₁)).toReal
        ≤ D * Real.sqrt (r - s) →
    (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
      -Y ≤ pointedNashEntropy S.base.metric K s t₁ x₁) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (structureComparisonConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y))) :=
  weighted_kernel_measure_comparison_bound_on_interval_all_dimensions hα hα₀ A Y D S hinterval
    hregular hflow hK hsr ht₀ ht₁ hslab x₀ x₁ hR hL0 hL1
end RicciFlow.Bamler.Structure
end
end

-- SK4: Prop8.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalWeightedComparisonAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI4k : MeasurableSpace M := borel M
private local instance skI4l : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop8.1` (weighted kernel measure comparison, printed entropy hypothesis; port
d69401746). Restates the type of (in `RicciFlow.Bamler.Structure`)
`weighted_kernel_measure_comparison_bound_printed_entropy_on_interval_all_dimensions` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop8_1_2
    {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1)
    (A : ℝ≥0) (Y : ℝ) (D : ℝ≥0)
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J)
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {s r t₀ t₁ : ℝ} (hsr : s < r) (ht₀ : r ≤ t₀) (ht₁ : r ≤ t₁)
    (hslab : Icc s (max t₀ t₁) ⊆ J.carrier) (x₀ x₁ : M)
    (hR : ∀ y, -(A : ℝ) / (r - s) ≤ metricScalarAt (S.base.metric s) y)
    (hL0 : t₀ - r ≤ (D : ℝ) ^ 2 * (r - s))
    (hL1 : t₁ - r ≤ kernelComparisonTimeScale (Module.finrank ℝ E) A *
      (α₀ - α₁) / (1 - α₀) * (r - s)) :
    let hKslab := hK s (max t₀ t₁) (hsr.trans_le (ht₀.trans (le_max_left _ _))) hslab
    letI : PreconnectedSpace M :=
      hKslab.preconnectedSpace (hsr.trans_le (ht₀.trans (le_max_left _ _)))
    (riemannianWassersteinOne (S.base.metric r)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₀ (le_max_left _ _) x₀)
      (conjugateKernelProbability S.base.metric K hKslab hsr.le ht₁ (le_max_right _ _) x₁)).toReal
        ≤ D * Real.sqrt (r - s) →
    (-Y ≤ pointedNashEntropy S.base.metric K s t₀ x₀ ∨
      (t₁ - (t₀ - s) ∈ J.carrier ∧
        -Y ≤ pointedNashEntropy S.base.metric K (t₁ - (t₀ - s)) t₁ x₁)) →
    (conjugateKernelMeasure S.base.metric K t₁ x₁ s).withDensity
        (fun y => ENNReal.ofReal (Real.exp (α₁ * kernelPotential S.base.metric K s t₁ x₁ y))) ≤
      ENNReal.ofReal (structureComparisonPrintedConstant (Module.finrank ℝ E) A Y D α₀ α₁) •
        (conjugateKernelMeasure S.base.metric K t₀ x₀ s).withDensity
          (fun y => ENNReal.ofReal (Real.exp (α₀ * kernelPotential S.base.metric K s t₀ x₀ y))) :=
  weighted_kernel_measure_comparison_bound_printed_entropy_on_interval_all_dimensions hα hα₀ A Y D S
    hinterval hregular hflow hK hsr ht₀ ht₁ hslab x₀ x₁ hR hL0 hL1
end RicciFlow.Bamler.Structure
end
end

-- SK4: second batch (HEAD f6984cc81, df60aa5ce, 9cc27625c; Lanes A and C)
section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ledger `T3.ConeEngine.RowProperShells` over five children (f6984cc81). Restates the type of
`RicciFlow.Bamler.Structure.rowProperShells_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RowProperShells
    {k Δ : ℕ}
    (hstatic : SK.T3_RowStaticPropagation.{u} E k)
    (hsplit : SK.T3_RowRadialSplitting.{u} E k)
    (hent : SK.T3_RowEntropyFloor.{u} E k)
    (hcpt : SK.T3_RowShellCompactness.{u} E k)
    (hlink : SK.T3_RowUnitLink.{u} E k) :
    SK.T3_RowProperShells.{u} E k Δ :=
  RicciFlow.Bamler.Structure.rowProperShells_of_children hstatic hsplit hent hcpt hlink

/-- Ledger `T3.ConeEngine.RowShellCompactness` (proved, f6984cc81). Restates the type of
`RicciFlow.Bamler.Structure.rowShellCompactness` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_RowShellCompactness
    {k : ℕ} :
    SK.T3_RowShellCompactness.{u} E k :=
  RicciFlow.Bamler.Structure.rowShellCompactness

/-- Ledger `T3.CodimTwoFlatLimitScalar` over the good-region child (df60aa5ce). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoFlatLimitScalar_of_goodRegions` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoFlatLimitScalar
    {n : ℕ}
    (h : SK.T3_CodimTwoGoodRegion.{u} n) :
    SK.T3_CodimTwoFlatLimitScalar.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoFlatLimitScalar_of_goodRegions h

/-- Ledger `Prop16.1` in the model `E`, generic frontier (9cc27625c). Restates the type of
`RicciFlow.Bamler.Structure.canonicalCodimTwoRegularityGen_frontier` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_canonicalGen_frontier
    {n : ℕ}
    (hdim : Module.finrank ℝ E = n)
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{u} E n)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E n)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E n) :
    SK.Prop16_1_CanonicalGen.{u} E n :=
  RicciFlow.Bamler.Structure.canonicalCodimTwoRegularityGen_frontier hdim hFlatG hConeLimG hDegG

/-- Ledger `Prop16.1`, uniform native form, generic frontier without model transport (9cc27625c).
Restates the type of `RicciFlow.Bamler.Structure.nativeCodimTwoRegularity_frontierGen` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_native_frontierGen
    {n : ℕ}
    (hdim : Module.finrank ℝ E = n)
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{u} E n)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E n)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E n) :
    SK.Prop16_1_Native.{u} E :=
  RicciFlow.Bamler.Structure.nativeCodimTwoRegularity_frontierGen hdim hFlatG hConeLimG hDegG

/-- Ledger `T3.EpsRegCodimTwoDomain`, generic frontier without model transport (9cc27625c). Restates
the type of `RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontierGen` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_EpsRegCodimTwoDomain_frontierGen
    (hdim : Module.finrank ℝ E = 4)
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{u} E 4)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E 4)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E 4) :
    SK.T3_EpsRegCodimTwoDomainStatement.{u} E :=
  RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontierGen hdim hFlatG hConeLimG hDegG

/-- Ledger `Cor16.2` (working assumption at `Δ = 2`), generic frontier without model transport
(9cc27625c). Restates the type of `RicciFlow.Bamler.Structure.workingAssumptionTwo_frontierGen` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Cor16_2_frontierGen
    (hdim : Module.finrank ℝ E = 4)
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{u} E 4)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E 4)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E 4) :
    SK.T3_WorkingAssumptionStatement.{u} E 2 :=
  RicciFlow.Bamler.Structure.workingAssumptionTwo_frontierGen hdim hFlatG hConeLimG hDegG

/-- Ledger `T3.CodimTwoModelTransport` from the generic children (9cc27625c). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoModelTransport_of_gen_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoModelTransport_gen
    {n : ℕ}
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{u} E n)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E n)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E n) :
    SK.T3_CodimTwoModelTransport.{u} E n :=
  RicciFlow.Bamler.Structure.codimTwoModelTransport_of_gen_children hFlatG hConeLimG hDegG

/-- Ledger `Prop16.1`, canonical frame recovered from the generic frontier at `E = ℝⁿ` (9cc27625c).
Restates the type of `RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_frontier_viaGen` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop16_1_canonical_frontier_viaGen
    {n : ℕ}
    (hFlat : SK.T3_CodimTwoFlatLimitScalar.{u} n)
    (hConeLim : SK.T3_CodimTwoConeSliceLimit.{u} n)
    (hDeg : SK.T3_CodimTwoHalfSpaceDegree.{u} n) :
    SK.Prop16_1_Canonical.{u} n :=
  RicciFlow.Bamler.Structure.canonicalCodimTwoRegularity_frontier_viaGen hFlat hConeLim hDeg

end RicciFlow.Bamler.Structure
end

-- SK5: Lanes A and C, statement-level edges (HEAD d0b776e55)
section
set_option autoImplicit false
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Ledger `T3.FactorTenEntropyScaleScaling` (proved, no children; 998b7debc). Restates the type of
`RicciFlow.Bamler.Structure.factorTenEntropyScaleScaling` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_FactorTenEntropyScaleScaling :
    SK.T3_FactorTenEntropyScaleScaling.{u} E :=
  RicciFlow.Bamler.Structure.factorTenEntropyScaleScaling

/-- Ledger `Prop17.3` frontier with the factor-ten scaling discharged, over four open inputs
(38e8695fb). Restates the type of `RicciFlow.Bamler.Structure.prop173_frontier_four` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_frontier_four
    (hChart : SK.T3_SliceChart.{u, uE})
    (hCodim2 : SK.T3_EpsRegCodimTwoDomainStatement.{u} E)
    (hLim : SK.T3_CentredSplitStaticEntropyLimit.{u} E)
    (hCharts : SK.T3_ConeLinkCharts.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_frontier_four hChart hCodim2 hLim hCharts

/-- Ledger `Prop17.3` frontier over the three generic codimension-two children (38e8695fb). Restates
the type of `RicciFlow.Bamler.Structure.prop173_frontier_codimTwoGen` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_3_frontier_codimTwoGen
    (hdim : Module.finrank ℝ E = 4)
    (hChart : SK.T3_SliceChart.{u, uE})
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{u} E 4)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E 4)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E 4)
    (hLim : SK.T3_CentredSplitStaticEntropyLimit.{u} E)
    (hCharts : SK.T3_ConeLinkCharts.{u} E) :
    SK.Prop17_3.{u} E :=
  RicciFlow.Bamler.Structure.prop173_frontier_codimTwoGen hdim hChart hFlatG hConeLimG hDegG hLim
    hCharts

/-- Ledger `T3.CodimTwoHalfSpaceDegreeGen` over the mod-2 degree and area-inequality children
(902ccd6b4). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoHalfSpaceDegreeGen_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoHalfSpaceDegreeGen_children (n : ℕ)
    (hDeg : SK.T3_SmoothMapEvenFiber.{u, uE})
    (hArea : SK.T3_SmoothMapImageVolume.{u, uE}) :
    SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E n :=
  RicciFlow.Bamler.Structure.codimTwoHalfSpaceDegreeGen_of_children n hDeg hArea

/-- Ledger `T3.CodimTwoHalfSpaceDegree` (canonical) over the two children at `E = ℝⁿ` (902ccd6b4).
Restates the type of `RicciFlow.Bamler.Structure.codimTwoHalfSpaceDegree_of_children` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoHalfSpaceDegree_children (n : ℕ)
    (hDeg : SK.T3_SmoothMapEvenFiber.{u, 0})
    (hArea : SK.T3_SmoothMapImageVolume.{u, 0}) :
    SK.T3_CodimTwoHalfSpaceDegree.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoHalfSpaceDegree_of_children n hDeg hArea

/-- Ledger `T3.CodimTwoConeSliceLimit` over the family, tightness and slice-gradient children
(8fda15f7b). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoConeSliceLimit_of_open_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoConeSliceLimit_children {n : ℕ}
    (hFam : SK.T3_CodimTwoConeFamily.{u} n)
    (hTight : SK.T3_CodimTwoConeTightness.{u} n)
    (hGrad : SK.T3_CodimTwoSliceGradientBound.{u} n) :
    SK.T3_CodimTwoConeSliceLimit.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoConeSliceLimit_of_open_children hFam hTight hGrad

/-- Ledger `T3.CodimTwoConeSliceLimitGen` over the three generic children (8fda15f7b). Restates the
type of `RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_open_children` over the `SK` nodes.
-/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoConeSliceLimitGen_children {n : ℕ}
    (hFam : SK.T3_CodimTwoConeFamilyGen.{u} E n)
    (hTight : SK.T3_CodimTwoConeTightnessGen.{u} E n)
    (hGrad : SK.T3_CodimTwoSliceGradientBoundGen.{u} E n) :
    SK.T3_CodimTwoConeSliceLimitGen.{u} E n :=
  RicciFlow.Bamler.Structure.codimTwoConeSliceLimitGen_of_open_children hFam hTight hGrad

/-- Ledger `T3.CodimTwoConeLinkVolume` (`eq_vol_link`, proved; 8fda15f7b). Restates the type of
`RicciFlow.Bamler.Structure.codimTwoConeLinkVolume` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoConeLinkVolume (n : ℕ) :
    SK.T3_CodimTwoConeLinkVolume.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoConeLinkVolume n

/-- Ledger `T3.CodimTwoConeLinkVolumeGen` (`eq_vol_link`, generic model, proved; 8fda15f7b).
Restates the type of `RicciFlow.Bamler.Structure.codimTwoConeLinkVolumeGen` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoConeLinkVolumeGen (n : ℕ) :
    SK.T3_CodimTwoConeLinkVolumeGen.{u} E n :=
  RicciFlow.Bamler.Structure.codimTwoConeLinkVolumeGen n

/-- Ledger `T3.CodimTwoFlatLimitScalarGen` over the generic good-region child (87561a203). Restates
the type of `RicciFlow.Bamler.Structure.codimTwoFlatLimitScalarGen_of_goodRegions` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_CodimTwoFlatLimitScalarGen_goodRegions {n : ℕ}
    (h : SK.T3_CodimTwoGoodRegionGen.{u} E n) :
    SK.T3_CodimTwoFlatLimitScalarGen.{u} E n :=
  RicciFlow.Bamler.Structure.codimTwoFlatLimitScalarGen_of_goodRegions h

/-- Ledger `T3.CodimTwoGoodRegionGen`: at `E = ℝⁿ` it is the canonical good-region child
(87561a203). Restates the type of `RicciFlow.Bamler.Structure.codimTwoGoodRegion_euclidean_iff` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoGoodRegion_euclidean_iff (n : ℕ) :
    SK.T3_CodimTwoGoodRegionGen.{u} (EuclideanSpace ℝ (Fin n)) n ↔
      SK.T3_CodimTwoGoodRegion.{u} n :=
  RicciFlow.Bamler.Structure.codimTwoGoodRegion_euclidean_iff n

/-- Ledger `T3.EpsRegCodimTwoDomain`, generic frontier with the good-region child in place of the
flat-limit child (87561a203). Restates the type of
`RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontierGen'` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_EpsRegCodimTwoDomain_frontierGen_good
    (hdim : Module.finrank ℝ E = 4)
    (hGood : SK.T3_CodimTwoGoodRegionGen.{u} E 4)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{u} E 4)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{u} E 4) :
    SK.T3_EpsRegCodimTwoDomainStatement.{u} E :=
  RicciFlow.Bamler.Structure.epsRegCodimTwoDomain_frontierGen' hdim hGood hConeLimG hDegG

/-- Ledger `T3.CodimTwoGoodRegionGen` is equivalent to its subsequence form (87561a203). Restates
the type of `RicciFlow.Bamler.Structure.codimTwoGoodRegionGen_iff_subseq` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_CodimTwoGoodRegionGen_iff_subseq {n : ℕ} :
    SK.T3_CodimTwoGoodRegionGen.{u} E n ↔ SK.T3_CodimTwoGoodRegionSubseqGen.{u} E n :=
  RicciFlow.Bamler.Structure.codimTwoGoodRegionGen_iff_subseq

/-- Ledger `T3.ConeEngine.RadialHessianLimit` over the two window children (a44c4e2e5). Restates the
type of `RicciFlow.Bamler.Structure.radialHessianLimit_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RadialHessianLimit_window {k : ℕ}
    (hW : SK.T3_RadialWindowConvergence.{u} E k)
    (hT : SK.T3_RadialWindowTransfer.{u} E k) :
    SK.T3_RadialHessianLimit.{u} E k :=
  RicciFlow.Bamler.Structure.radialHessianLimit_of_children hW hT

/-- Ledger `T3.ConeEngine.RadialEnergyTest` over the two window children (a44c4e2e5). Restates the
type of `RicciFlow.Bamler.Structure.radialEnergyTest_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RadialEnergyTest_window {k : ℕ}
    (hW : SK.T3_RadialWindowConvergence.{u} E k)
    (hT : SK.T3_RadialWindowTransfer.{u} E k) :
    SK.T3_RadialEnergyTest.{u} E k :=
  RicciFlow.Bamler.Structure.radialEnergyTest_of_children hW hT

/-- Ledger `T3.ConeEngine.RadialPairingTest` over the two window children (a44c4e2e5). Restates the
type of `RicciFlow.Bamler.Structure.radialPairingTest_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RadialPairingTest_window {k : ℕ}
    (hW : SK.T3_RadialWindowConvergence.{u} E k)
    (hT : SK.T3_RadialWindowTransfer.{u} E k) :
    SK.T3_RadialPairingTest.{u} E k :=
  RicciFlow.Bamler.Structure.radialPairingTest_of_children hW hT

/-- Ledger `T3.ConeEngine.RowMaximalStaticSlice` over its four children (04b5fefdc). The tail child
`SK.T3_RowSliceTail` is circular as stated (REVISE d0b776e55); the live closure is
`SK.edge_T3_RowMaximalStaticSlice_childrenWA`. Restates the type of
`RicciFlow.Bamler.Structure.rowMaximalStaticSlice_of_children` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RowMaximalStaticSlice_children {k Δ : ℕ}
    (hpres : SK.T3_RowSlicePresentation.{u} E k Δ)
    (hric : SK.T3_RowSliceRicciFlat.{u} E k)
    (hsplit : SK.T3_RowSliceSplitting.{u} E k)
    (htail : SK.T3_RowSliceTail.{u} E k) :
    SK.T3_RowMaximalStaticSlice.{u} E k Δ :=
  RicciFlow.Bamler.Structure.rowMaximalStaticSlice_of_children hpres hric hsplit htail

/-- Ledger `T3.ConeEngine.RowMaximalStaticSlice` over the non-circular tail child under WA(Δ),
`3 ≤ Δ` (d0b776e55). Restates the type of
`RicciFlow.Bamler.Structure.rowMaximalStaticSlice_of_childrenWA` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RowMaximalStaticSlice_childrenWA {k Δ : ℕ}
    (hΔ : 3 ≤ Δ)
    (hpres : SK.T3_RowSlicePresentation.{u} E k Δ)
    (hric : SK.T3_RowSliceRicciFlat.{u} E k)
    (hsplit : SK.T3_RowSliceSplitting.{u} E k)
    (htail : SK.T3_RowSliceTailWA.{u} E k Δ) :
    SK.T3_RowMaximalStaticSlice.{u} E k Δ :=
  RicciFlow.Bamler.Structure.rowMaximalStaticSlice_of_childrenWA hΔ hpres hric hsplit htail

/-- Ledger `T3.ConeEngine.SplitStaticChartImmersion` (proved; d0b776e55). Restates the type of
`RicciFlow.Bamler.Structure.splitStaticChartImmersion` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_SplitStaticChartImmersion {k : ℕ} :
    SK.T3_SplitStaticChartImmersion.{u, uE} E k :=
  RicciFlow.Bamler.Structure.splitStaticChartImmersion

/-- Ledger `T3.ConeEngine.ConeLinkOrientation` over the thickening and immersion children
(d0b776e55). Restates the type of `RicciFlow.Bamler.Structure.coneLinkOrientation_of_children` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_ConeLinkOrientation_children {k m : ℕ}
    (hB : SK.T3_ImmersedThickeningOrientation.{u, 0, uE, u})
    (hC : SK.T3_SplitStaticChartImmersion.{u, uE} E k) :
    SK.T3_ConeLinkOrientation.{u} E k m :=
  RicciFlow.Bamler.Structure.coneLinkOrientation_of_children hB hC

/-- Ledger `T3.ConeEngine.ConeLinkOrientation` over the open thickening child only (d0b776e55).
Restates the type of `RicciFlow.Bamler.Structure.coneLinkOrientation_of_thickening` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_ConeLinkOrientation_thickening {k m : ℕ}
    (hB : SK.T3_ImmersedThickeningOrientation.{u, 0, uE, u}) :
    SK.T3_ConeLinkOrientation.{u} E k m :=
  RicciFlow.Bamler.Structure.coneLinkOrientation_of_thickening hB

/-- Ledger `T3.ConeEngine.RowStaticPropagation` over the open scalar-convergence child (d0b776e55).
Restates the type of `RicciFlow.Bamler.Structure.rowStaticPropagation_of_scalarConvergence` over the
`SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_RowStaticPropagation_scalarConvergence {k : ℕ}
    (hscalar : SK.T3_RowChartScalarConvergence.{u} E k) :
    SK.T3_RowStaticPropagation.{u} E k :=
  RicciFlow.Bamler.Structure.rowStaticPropagation_of_scalarConvergence hscalar

end RicciFlow.Bamler.Structure
end

-- SK5: Lane B, statement-level edges (HEAD d0b776e55)
section
set_option autoImplicit false
universe u uE uH uM
namespace RicciFlow.Bamler.Structure

/-- Ledger `Prop12.1` with spacetime closeness (PARTIAL; 14d602505). The source's sup-in-time
closeness is refuted (REVISE b065b2e30). Restates the type of
`RicciFlow.Bamler.Structure.prop121Closeness` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop12_1 :
    SK.Prop12_1_Closeness.{uE, uH, uM} :=
  RicciFlow.Bamler.Structure.prop121Closeness

/-- Ledger `Lem12.8` with spacetime closeness (3bdabe100). Restates the type of
`RicciFlow.Bamler.Structure.lem128` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Lem12_8 :
    SK.Lem12_8.{uE, uH, uM} :=
  RicciFlow.Bamler.Structure.lem128

/-- Ledger `T3.Claim12_14` (Claim 12.14, proved; 3bdabe100). Restates the type of
`RicciFlow.Bamler.Structure.claim1214` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Claim12_14 :
    SK.T3_Claim12_14.{uE, uH, uM} :=
  RicciFlow.Bamler.Structure.claim1214

/-- Ledger `Lem12.8` over Claim 12.14 (3bdabe100). Restates the type of
`RicciFlow.Bamler.Structure.lem128_of_claim1214` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Lem12_8_claim
    (hclaim : SK.T3_Claim12_14.{uE, uH, uM}) :
    SK.Lem12_8.{uE, uH, uM} :=
  RicciFlow.Bamler.Structure.lem128_of_claim1214 hclaim

/-- Ledger `T3.SliceChartNormalOscillation` (proved via Jacobi fields; 911ce154f). Restates the type
of `RicciFlow.Bamler.Structure.sliceChartNormalOscillation` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_SliceChartNormalOscillation :
    SK.T3_SliceChartNormalOscillation.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartNormalOscillation

/-- Ledger `T3.UniformChart` (proved unconditionally; 911ce154f). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartUniformChart` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_UniformChart :
    SK.T3_UniformChart.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartUniformChart

/-- Ledger `T3.Oscillation` from Lemma 9.15(b) at order two (911ce154f). Restates the type of
`RicciFlow.Bamler.Structure.sliceChartOscillation_of_interiorModel` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_Oscillation_interiorModel
    (h2 : SK.Lem9_15b.{u, uE} 2) :
    SK.T3_Oscillation.{u, uE} :=
  RicciFlow.Bamler.Structure.sliceChartOscillation_of_interiorModel h2

/-- Ledger `T3.SliceChart` from Lemma 9.15(b) at orders two and three only (911ce154f). Restates the
type of `RicciFlow.Bamler.Structure.selectedFiberSliceChartStatement_of_interiorModel` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_T3_SliceChart_interiorModel
    (h2 : SK.Lem9_15b.{u, uE} 2) (h3 : SK.Lem9_15b.{u, uE} 3) :
    SK.T3_SliceChart.{u, uE} :=
  RicciFlow.Bamler.Structure.selectedFiberSliceChartStatement_of_interiorModel h2 h3

end RicciFlow.Bamler.Structure


/-- Ledger `Lem9.15` (b) at order two over the joint-smoothness and evolution children (ce2380fd4);
the evolution child may be false as stated (dimension-free constant 4). Restates the type of
`Bamler.StdParabolic.stdParabolicInteriorModelAt_two_of` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Lem9_15b_two
    (hJ : RicciFlow.Bamler.Skeleton.SK.T3_HessianJointSmooth.{u, uE})
    (hEv : RicciFlow.Bamler.Skeleton.SK.T3_HessianEvolution.{u, uE}) :
    RicciFlow.Bamler.Skeleton.SK.Lem9_15b.{u, uE} 2 :=
  _root_.Bamler.StdParabolic.stdParabolicInteriorModelAt_two_of hJ hEv

/-- Ledger `Lem9.15` (b) at order three over the two order-two children and the order-three child
(ce2380fd4). Restates the type of `Bamler.StdParabolic.stdParabolicInteriorModelAt_three_of` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Lem9_15b_three
    (hJ : RicciFlow.Bamler.Skeleton.SK.T3_HessianJointSmooth.{u, uE})
    (hEv : RicciFlow.Bamler.Skeleton.SK.T3_HessianEvolution.{u, uE})
    (h3 : RicciFlow.Bamler.Skeleton.SK.T3_ThirdOrderHeat.{u, uE}) :
    RicciFlow.Bamler.Skeleton.SK.Lem9_15b.{u, uE} 3 :=
  _root_.Bamler.StdParabolic.stdParabolicInteriorModelAt_three_of hJ hEv h3

end

-- SK5: Lane C, receiver applications 009 and 010 (HEAD d0b776e55)
section
set_option autoImplicit false
noncomputable section
open DifferentialGeometry RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy

/-- Ledger `Prop17.1` receiver form (`T3.ReceiverApplication`, application 009: codimension two
through the three generic children; a44c4e2e5). Valid; superseded as headline by 010. h17 NOT
discharged. Restates the type of
`RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowAlmostConeSteps`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_BamlerUnitSplitStatic_009
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : SK.Prop17_3.{max u uE} E)
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{max u uE} E 4)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{max u uE} E 4)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{max u uE} E 4)
    (hmax : SK.T3_RowMaximalStaticSlice.{max u uE} E 1 3)
    (hrad : SK.T3_RadialIdentities.{max u uE} E 1)
    (hshell : SK.T3_RowProperShells.{max u uE} E 1 3)
    (hcone : SK.T3_HessianConeStructure.{max u uE} E 1 2) :
    SK.Prop17_1_BamlerUnitSplitStatic E N :=
  bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowAlmostConeSteps
    h173 hFlatG hConeLimG hDegG hmax hrad hshell hcone

/-- Ledger `Prop17.1` receiver form (`T3.ReceiverApplication`, application 010, the headline h17
assembly: row-maximal slice split into its four children with the WA tail; d0b776e55). h17 NOT
discharged. Restates the type of
`RicciFlow.VolumeDichotomy.bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowSliceChildren`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.edge_Prop17_1_BamlerUnitSplitStatic_010
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : SK.Prop17_3.{max u uE} E)
    (hFlatG : SK.T3_CodimTwoFlatLimitScalarGen.{max u uE} E 4)
    (hConeLimG : SK.T3_CodimTwoConeSliceLimitGen.{max u uE} E 4)
    (hDegG : SK.T3_CodimTwoHalfSpaceDegreeGen.{max u uE} E 4)
    (hpres : SK.T3_RowSlicePresentation.{max u uE} E 1 3)
    (hric : SK.T3_RowSliceRicciFlat.{max u uE} E 1)
    (hsplit : SK.T3_RowSliceSplitting.{max u uE} E 1)
    (htail : SK.T3_RowSliceTailWA.{max u uE} E 1 3)
    (hrad : SK.T3_RadialIdentities.{max u uE} E 1)
    (hshell : SK.T3_RowProperShells.{max u uE} E 1 3)
    (hcone : SK.T3_HessianConeStructure.{max u uE} E 1 2) :
    SK.Prop17_1_BamlerUnitSplitStatic E N :=
  bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowSliceChildren
    h173 hFlatG hConeLimG hDegG hpres hric hsplit htail hrad hshell hcone

end RicciFlow.VolumeDichotomy
end
end

-- SK5: Prop9.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalDistanceExpansionAllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Entropy
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI5_1 : MeasurableSpace M := borel M
private local instance skI5_2 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop9.1` (W₁ distance expansion, all dimensions, original interval; port 1ae959078).
Restates the type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.wassersteinOne_le_on_interval_all_dimensions` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop9_1_2
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T T₁ δ r Y D β w v : ℝ} {p : M} (h : IsAlmostSelfsimilar S K T δ r p)
    (hT₁ : T₁ ∈ J.carrier) (hβ : 0 < β)
    (hsmall : δ ≤ distanceExpansionThreshold (Module.finrank ℝ E) Y D β)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hsep : |T - T₁| ≤ β⁻¹ * r ^ 2)
    (hw : w ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2))
    (hv : v ∈ Icc (min T T₁ - β⁻¹ * r ^ 2) (min T T₁ - β * r ^ 2)) (q : M) :
    let haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    let hslab : Icc (splittingStart T δ r) (max T T₁) ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩) (by
        rcases le_total T T₁ with hh | hh
        · simpa only [max_eq_right hh] using hT₁
        · simpa only [max_eq_left hh] using h.time_domain ⟨haT.le, le_rfl⟩)
    let hKslab := hK (splittingStart T δ r) (max T T₁) (haT.trans_le (le_max_left _ _)) hslab
    letI : PreconnectedSpace M := hKslab.preconnectedSpace (haT.trans_le (le_max_left _ _))
    let hδβ := hsmall.trans
      (distanceExpansionThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ le_rfl hsep hw
    let hv' := distanceExpansion_time_valid hβ h.epsilon_pos h.radius_pos hδβ le_rfl hsep hv
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.1.le (le_max_left _ _) p)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.2.le
        (le_max_right _ _) q)).toReal
        ≤ D * r →
    (riemannianWassersteinOne (S.base.metric v)
      (conjugateKernelProbability S.base.metric K hKslab hv'.1 hv'.2.1.le (le_max_left _ _) p)
      (conjugateKernelProbability S.base.metric K hKslab hv'.1 hv'.2.2.le
        (le_max_right _ _) q)).toReal ≤
      distanceExpansionBound (Module.finrank ℝ E) Y D β * r :=
  IsAlmostSelfsimilar.wassersteinOne_le_on_interval_all_dimensions hinterval hregular hflow hK h hT₁
    hβ hsmall hanchor hsep hw hv q
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop10.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.TwoPoleAlmostStaticOriginal`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
/-- Ledger `Prop10.1` (two selfsimilar poles give scale-normalized almost staticity, original
interval; port 1ae959078). Restates the type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles_on_interval` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop10_1_2
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {T U δ ε r Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hsecond : IsAlmostSelfsimilar S K U δ r q)
    (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsep : β * r ^ 2 ≤ U - T) (hgap : U - T ≤ β⁻¹ * r ^ 2)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hw : w ∈ Icc (T - β⁻¹ * r ^ 2) T) :
    let horder : T ≤ U :=
      sub_nonneg.mp ((mul_nonneg hβ.le (sq_nonneg r)).trans hsep)
    let haT : splittingStart T δ r < T :=
      sub_lt_self T (mul_pos (inv_pos.mpr h.epsilon_pos) (sq_pos_of_pos h.radius_pos))
    let haU : splittingStart U δ r < U :=
      sub_lt_self U (mul_pos (inv_pos.mpr hsecond.epsilon_pos)
        (sq_pos_of_pos hsecond.radius_pos))
    let hslab : Icc (splittingStart T δ r) U ⊆ J.carrier :=
      hinterval.out (h.time_domain ⟨le_rfl, haT.le⟩)
        (hsecond.time_domain ⟨haU.le, le_rfl⟩)
    let hKslab := hK (splittingStart T δ r) U (haT.trans_le horder) hslab
    letI : PreconnectedSpace M := hKslab.preconnectedSpace (haT.trans_le horder)
    let hδβ := (hsmall.trans
      (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
        (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ
      (le_refl (splittingStart T δ r))
      (by
        rw [abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith only [hgap])
      (by simpa only [min_eq_left horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.1 horder p)
      (conjugateKernelProbability S.base.metric K hKslab hw'.1 hw'.2.2 le_rfl q)).toReal ≤ D * r →
    IsScaleNormalizedAlmostStatic S K T ε r p :=
  IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles_on_interval hinterval hregular
    hflow hK h hsecond hβ hε hsep hgap hsmall hanchor hw
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop10.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.TwoPoleAlmostStaticScale`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
/-- Ledger `Prop10.1` (two selfsimilar poles give scale-normalized almost staticity; port
1ae959078). Restates the type of (in `RicciFlow.Bamler.Structure`)
`IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop10_1_3
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J}
    {K : KernelFunction M} {a b T U δ ε r Y D β w : ℝ} {p q : M}
    (h : IsAlmostSelfsimilar S K T δ r p) (hsecond : IsAlmostSelfsimilar S K U δ r q)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hUb : U ≤ b)
    (hβ : 0 < β) (hε : ε ∈ Ioo (0 : ℝ) 1)
    (hsep : β * r ^ 2 ≤ U - T) (hgap : U - T ≤ β⁻¹ * r ^ 2)
    (hsmall : δ ≤ twoPoleAlmostStaticThreshold (Module.finrank ℝ E) Y D β ε)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p)
    (hw : w ∈ Icc (T - β⁻¹ * r ^ 2) T) :
    let horder : T ≤ U :=
      sub_nonneg.mp ((mul_nonneg hβ.le (sq_nonneg r)).trans hsep)
    let hδβ := (hsmall.trans
      (twoPoleAlmostStaticThreshold_le (Module.finrank ℝ E) Y D β ε).1).trans
        (initialCrossPotentialThreshold_pos_le (Module.finrank ℝ E) Y D hβ).2
    let hw' := distanceExpansion_initial_time_valid hβ h.epsilon_pos hδβ ha
      (by
        rw [abs_of_nonpos (sub_nonpos.mpr horder)]
        linarith only [hgap])
      (by simpa only [min_eq_left horder] using hw)
    (riemannianWassersteinOne (S.base.metric w)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.1 hTb p)
      (conjugateKernelProbability S.base.metric K hK hw'.1 hw'.2.2 hUb q)).toReal ≤ D * r →
    IsScaleNormalizedAlmostStatic S K T ε r p :=
  IsAlmostSelfsimilar.isScaleNormalizedAlmostStatic_of_two_poles h hsecond hS hK hg hflow hcarrier
    ha hTb hUb hβ hε hsep hgap hsmall hanchor hw
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop10.8 (proves, port)
--   from `RicciFlow.Bamler.Structure.AlmostEuclideanSplittingOriginal`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
/-- Ledger `Prop10.8` (separated selfsimilar poles give a weak splitting map, original interval;
port 1ae959078). Restates the type of (in `RicciFlow.Bamler.Structure`)
`exists_weakSplittingMap_of_separated_selfsimilar_poles_on_interval_of_lt_finrank` over the `SK`
nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop10_8_2
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M]
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J}
    (hinterval : OrdConnected J.carrier) (hregular : interior J.carrier ⊆ J.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric J.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric J.carrier K)
    {δ r Y D ε ℓ β D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ r (p i))
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k < Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hβ : β ≤ potentialSeparationPoleGap (Module.finrank ℝ E))
    (hgap : ∀ i, U i - U i₀ ≤ β * (ℓ * r) ^ 2)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingSelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - r ^ 2) (U i) (p i)) :
    let a := splittingStart (U i₀) δ r
    let haT : a < U i₀ := sub_lt_self (U i₀)
      (mul_pos (inv_pos.mpr (h i₀).epsilon_pos) (sq_pos_of_pos (h i₀).radius_pos))
    let haU : ∀ i, splittingStart (U i) δ r < U i := fun i =>
      sub_lt_self (U i) (mul_pos (inv_pos.mpr (h i).epsilon_pos)
        (sq_pos_of_pos (h i).radius_pos))
    let hslab : ∀ i, Icc a (U i) ⊆ J.carrier := fun i =>
      hinterval.out ((h i₀).time_domain ⟨le_rfl, haT.le⟩)
        ((h i).time_domain ⟨(haU i).le, le_rfl⟩)
    let hKs := fun i => hK a (U i) (haT.trans_le (horder i)) (hslab i)
    letI : PreconnectedSpace M := (hKs i₀).preconnectedSpace (haT.trans_le (horder i₀))
    let hav : a ≤ U i₀ - 10 * r ^ 2 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      change U i₀ - δ⁻¹ * r ^ 2 ≤ _
      linarith only [hm]
    let haw : a ≤ U i₀ - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
    let hwT : U i₀ - r ^ 2 ≤ U i₀ := sub_le_self _ (sq_nonneg r)
    let hvT : U i₀ - 10 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric K (hKs i) haw (hwT.trans (horder i)) le_rfl (p i))
      (conjugateKernelProbability S.base.metric K (hKs i₀) hav hvT le_rfl (p i₀))).toReal ≤ D * r) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 * r ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
      exact hav.trans (by nlinarith only [hm, sq_nonneg r])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    Pairwise (fun i j => D₀ * ℓ * r ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2 * r ^ 2))
        (conjugateKernelProbability S.base.metric K (hKs i) havℓ
          (hvℓT.trans (horder i)) le_rfl (p i))
        (conjugateKernelProbability S.base.metric K (hKs j) havℓ
          (hvℓT.trans (horder j)) le_rfl (p j))).toReal) →
    Icc (splittingStart (U i₀) ε r) (U i₀) ⊆ J.carrier ∧
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε r (p i₀) y :=
  exists_weakSplittingMap_of_separated_selfsimilar_poles_on_interval_of_lt_finrank hinterval
    hregular hflow hK U p i₀ k h hε hℓ hk horder hβ hgap hDsep hcard hsmall hanchor
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop10.8 (proves, port)
--   from `RicciFlow.Bamler.Structure.AlmostEuclideanSplittingScale`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Bamler.Structure
/-- Ledger `Prop10.8` (separated selfsimilar poles give a weak splitting map at scale; port
1ae959078). Restates the type of (in `RicciFlow.Bamler.Structure`)
`exists_weakSplittingMap_of_separated_selfsimilar_poles_at_scale` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop10_8_3
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [CompactSpace M] [ConnectedSpace M]
    {ι : Type*} [Fintype ι] {J : RealTimeInterval}
    {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y D ε ℓ β D₀ : ℝ} (U : ι → ℝ) (p : ι → M) (i₀ : ι) (k : ℕ)
    (h : ∀ i, IsAlmostSelfsimilar S K (U i) δ r (p i))
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (hflow : Ioo a b ⊆ J.regular) (hcarrier : Icc a b ⊆ J.carrier)
    (ha : a ≤ splittingStart (U i₀) δ r) (hUb : ∀ i, U i ≤ b)
    (hε : 0 < ε) (hℓ : ℓ ∈ Ioc (0 : ℝ) 1) (hk : k ≤ Module.finrank ℝ E)
    (horder : ∀ i, U i₀ ≤ U i)
    (hβ : β ≤ potentialSeparationPoleGap (Module.finrank ℝ E))
    (hgap : ∀ i, U i - U i₀ ≤ β * (ℓ * r) ^ 2)
    (hDsep : potentialSeparationDistanceThreshold (Module.finrank ℝ E) Y ≤ D₀)
    (hcard : potentialSplittingCardinalityThreshold (Module.finrank ℝ E) Y D *
      (ℓ⁻¹) ^ k ≤ (Fintype.card ι : ℝ))
    (hsmall : δ ≤ potentialSplittingSelfsimilarThreshold (Module.finrank ℝ E) Y D ε ℓ)
    (hanchor : ∀ i, -Y ≤ pointedNashEntropy S.base.metric K (U i - r ^ 2) (U i) (p i)) :
    let hav : a ≤ U i₀ - 10 * r ^ 2 := by
      have hδ10 : δ ≤ 1 / 10 := ((hsmall.trans (min_le_right _ _)).trans
        (min_le_left _ _)).trans (min_le_left _ _)
      have hinv := inv_anti₀ (h i₀).epsilon_pos hδ10
      norm_num at hinv
      have hm := mul_le_mul_of_nonneg_right hinv (sq_nonneg r)
      have hh : a ≤ U i₀ - δ⁻¹ * r ^ 2 := ha
      linarith only [hh, hm]
    let haw : a ≤ U i₀ - r ^ 2 := hav.trans (by nlinarith only [sq_nonneg r])
    let hwT : U i₀ - r ^ 2 ≤ U i₀ := sub_le_self _ (sq_nonneg r)
    let hvT : U i₀ - 10 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    (∀ i, (riemannianWassersteinOne (S.base.metric (U i₀ - r ^ 2))
      (conjugateKernelProbability S.base.metric K hK haw (hwT.trans (horder i)) (hUb i) (p i))
      (conjugateKernelProbability S.base.metric K hK hav hvT (hUb i₀) (p i₀))).toReal ≤ D * r) →
    let havℓ : a ≤ U i₀ - 2 * ℓ ^ 2 * r ^ 2 := by
      have hh : ℓ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ hℓ.1.le hℓ.2 2
      have hm := mul_le_mul_of_nonneg_right hh (sq_nonneg r)
      exact hav.trans (by nlinarith only [hm, sq_nonneg r])
    let hvℓT : U i₀ - 2 * ℓ ^ 2 * r ^ 2 ≤ U i₀ := sub_le_self _ (by positivity)
    Pairwise (fun i j => D₀ * ℓ * r ≤
      (riemannianWassersteinOne (S.base.metric (U i₀ - 2 * ℓ ^ 2 * r ^ 2))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder i)) (hUb i) (p i))
        (conjugateKernelProbability S.base.metric K hK havℓ
          (hvℓT.trans (horder j)) (hUb j) (p j))).toReal) →
    ∃ y : Fin (k + 1) → ℝ → M → ℝ,
      IsWeakSplittingMap S.base.metric K (U i₀) ε r (p i₀) y :=
  exists_weakSplittingMap_of_separated_selfsimilar_poles_at_scale U p i₀ k h hS hK hg hflow hcarrier
    ha hUb hε hℓ hk horder hβ hgap hDsep hcard hsmall hanchor
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop6.2 (proves, port)
--   from `RicciFlow.Bamler.Structure.IntervalImprovedL2AllDimensions`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI5_3 : MeasurableSpace M := borel M
private local instance skI5_4 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop6.2` (improved weighted L² estimates, all dimensions, original interval; port
25b4e8b86). Restates the type of (in `RicciFlow.Bamler.Structure`)
`improved_weighted_L2_estimates_on_interval_all_dimensions` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop6_2
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hinterval : OrdConnected D.carrier) (hregular : interior D.carrier ⊆ D.regular)
    (hflow : RicciFlow.Geometry.Flow.IsRicciFlowOn S.base.metric D.carrier)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernelOn S.base.metric D.carrier K)
    {T r θ α Y : ℝ} (hr : 0 < r) (hslab : Icc (T - 2 * r ^ 2) T ⊆ D.carrier)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun t => kernelPotential S.base.metric K t T p
    let q := fun t => normGradSqFun (S.base.metric t) (f t)
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let t₀ := T - r ^ 2
    let τ₀ := T - t₀
    ((∫ t in (T - r ^ 2)..(T - θ * r ^ 2),
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
        q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
        Real.exp (2 * α * f t x) ∂ν t) ≤
      improvedL2Constant (Module.finrank ℝ E) Y * |Real.log θ|) ∧
    ((∫ x, (τ₀ * |metricScalarAt (S.base.metric t₀) x| +
      τ₀ * |laplacian (LeviCivita (S.base.metric t₀)) (S.base.metric t₀) (f t₀) x| +
      τ₀ * q t₀ x + Real.exp (α * f t₀ x) + 1) * Real.exp (2 * α * f t₀ x) ∂ν t₀) ≤
      improvedL2Constant (Module.finrank ℝ E) Y) :=
  improved_weighted_L2_estimates_on_interval_all_dimensions S hinterval hregular hflow hK hr hslab
    hθ p hα hN
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop6.2 (proves, port)
--   from `RicciFlow.Bamler.Structure.ImprovedL2`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M] [I.Boundaryless]
private local instance skI5_5 : MeasurableSpace M := borel M
private local instance skI5_6 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop6.2` (improved weighted L² estimates; port 25b4e8b86). Restates the type of (in
`RicciFlow.Bamler.Structure`) `improved_weighted_L2_estimates` over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop6_2_2
    {J : RealTimeInterval} (S : SolutionOn (I := I) (M := M) J) (hS : IsSolutionOn S)
    {a b T r θ α Y : ℝ} (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (ha : a ≤ T - 2 * r ^ 2) (hr : 0 < r) (hTb : T ≤ b)
    (hθ : θ ∈ Ioc (0 : ℝ) (1 / 2)) (p : M)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hN : -Y ≤ pointedNashEntropy S.base.metric K (T - 2 * r ^ 2) T p) :
    let f := fun t => kernelPotential S.base.metric K t T p
    let q := fun t => normGradSqFun (S.base.metric t) (f t)
    let ν := fun t => conjugateKernelMeasure S.base.metric K T p t
    let t₀ := T - r ^ 2
    let τ₀ := T - t₀
    ((∫ t in (T - r ^ 2)..(T - θ * r ^ 2),
      ∫ x, ((T - t) * normSq0S (S.base.metric t) x 2 (metricRicciAt (S.base.metric t) x) +
        (T - t) * normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (f t) x) +
        q t x + (T - t) * (q t x) ^ 2 + (1 / (T - t)) * Real.exp (α * f t x) + 1 / (T - t)) *
        Real.exp (2 * α * f t x) ∂ν t) ≤
      improvedL2Constant (Module.finrank ℝ E) Y * |Real.log θ|) ∧
    ((∫ x, (τ₀ * |metricScalarAt (S.base.metric t₀) x| +
      τ₀ * |laplacian (LeviCivita (S.base.metric t₀)) (S.base.metric t₀) (f t₀) x| +
      τ₀ * q t₀ x + Real.exp (α * f t₀ x) + 1) * Real.exp (2 * α * f t₀ x) ∂ν t₀) ≤
      improvedL2Constant (Module.finrank ℝ E) Y) :=
  improved_weighted_L2_estimates S hS hflow hcarrier hg hK ha hr hTb hθ p hα hN
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop12.21 (proves, port)
--   from `RicciFlow.Bamler.Structure.StrongSplittingProperties`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Calculus RicciFlow.Geometry.Operator
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance skI5_7 : MeasurableSpace M := borel M
private local instance skI5_8 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop12.21` (quantitative properties of strong splitting maps; port 25b4e8b86). Restates
the type of (in `RicciFlow.Bamler.Structure`) `IsStrongSplittingMap.quantitative_properties` over
the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop12_21
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α : ℝ} {z : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r z y)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b)
    (hflow : Ioo a T ⊆ J.regular) (hcarrier : Icc a T ⊆ J.carrier)
    (hδ : 0 < δ) (hε : ε ∈ Ioo (0 : ℝ) 1) (hr : 0 < r)
    (hsmall : δ ≤ strongSplittingPropertiesTolerance (Module.finrank ℝ E) ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / 8)) :
    (∀ (i j : Fin k) (t : ℝ), t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
      ∀ p ∈ Icc (1 : ℝ) ε⁻¹,
      (∫ x, |(S.base.metric t).inner x
        (gradientFun (S.base.metric t) (y i t) x)
        (gradientFun (S.base.metric t) (y j t) x) - (if i = j then 1 else 0)| ^ p *
        Real.exp (α * kernelPotential S.base.metric K t T z x)
        ∂conjugateKernelMeasure S.base.metric K T z t) ≤ ε) ∧
    (∀ (i : Fin k) (t : ℝ), t ∈ Icc (splittingStart T ε r) (splittingEnd T ε r) →
      ∀ m : ℕ, (m : ℝ) ≤ ε⁻¹ →
      |(∫ x, y i t x ^ (2 * m) ∂conjugateKernelMeasure S.base.metric K T z t) -
        (Nat.factorial (2 * m) : ℝ) / (Nat.factorial m : ℝ) * (T - t) ^ m| ≤
        ε * r ^ (2 * m)) ∧
    (∀ p ∈ Icc (0 : ℝ) ε⁻¹, ∀ q ∈ Icc (0 : ℝ) ε⁻¹,
      (∫ t in (splittingStart T ε r)..(splittingEnd T ε r), ∫ x,
        (∑ i : Fin k, normSq0S (S.base.metric t) x 2 (hessTensorAt (S.base.metric t) (y i t) x)) *
          (∑ j : Fin k, Real.sqrt (normGradSqFun (S.base.metric t) (y j t) x) ^ p) *
          (∑ l : Fin k, |y l t x| ^ q) *
          Real.exp (α * kernelPotential S.base.metric K t T z x)
          ∂conjugateKernelMeasure S.base.metric K T z t) ≤ ε * r ^ q) :=
  IsStrongSplittingMap.quantitative_properties hy hS hK hg ha hTb hflow hcarrier hδ hε hr hsmall hα
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop13.1 (proves, port)
--   from `RicciFlow.Bamler.Structure.AlmostRadialConstruction`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]
private local instance skI5_9 : MeasurableSpace M := borel M
private local instance skI5_10 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop13.1` (almost-radial homogeneous estimates; arrived with 4e063442d). Restates the
type of (in `RicciFlow.Bamler.Structure`) `IsStrongSplittingMap.almostRadial_homogeneous_estimates`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop13_1
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b T δ ε r α Y : ℝ} {p : M} {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K T δ r p y)
    (hss : IsAlmostSelfsimilar S K T δ r p) (hst : IsAlmostStatic S K T δ r p)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart T δ r) (hTb : T ≤ b) (hflow : Ioo a T ⊆ J.regular)
    (hε : 0 < ε) (hsmall : δ ≤ almostRadialThreshold (Module.finrank ℝ E) Y ε)
    (hα : α ∈ Icc (0 : ℝ) (1 / (5120 * ((Module.finrank ℝ E : ℝ) + 2))))
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (T - r ^ 2) T p) :
    let g := S.base.metric
    let q := almostRadialPotential g K T r p y
    let w := fun t x => Real.exp (α * kernelPotential g K t T p x)
    let ν := fun t => conjugateKernelMeasure g K T p t
    let B := uIcc (splittingStart T ε r) (splittingEnd T ε r)
    let Hq := fun t => ∫ x, normSq0S (g t) x 2
      (hessTensorAt (g t) (q t) x - (2 : ℝ) • (metricTensor0S (g t) x - ∑ i : Fin k,
        (differential1FormFun (I := I) (y i t) x).product
          (differential1FormFun (I := I) (y i t) x))) * w t x ∂ν t
    let Pq := fun i t => ∫ x, w t x * |(g t).inner x (gradientFun (g t) (q t) x)
      (gradientFun (g t) (y i t) x)| ∂ν t
    let Eq := fun t => ∫ x, |normGradSqFun (g t) (q t) x - 4 * q t x| * w t x ∂ν t
    let Dq := fun t => ∫ x, |deriv (fun s => q s x) t| * w t x ∂ν t
    let Fq := fun t => ∫ x, (|q t x| + normGradSqFun (g t) (q t) x) * w t x ∂ν t
    let A := fun F => ∫ t in (splittingStart T ε r)..(splittingEnd T ε r), F t
    ContMDiffOn (𝓘(ℝ).prod I) 𝓘(ℝ) ∞ (Function.uncurry q) (B ×ˢ univ) ∧
      IntegrableOn Hq B ∧ (∀ i, IntegrableOn (Pq i) B) ∧ IntegrableOn Eq B ∧
      IntegrableOn Dq B ∧
      r⁻¹ ^ 2 * A Hq ≤ ε ∧ (∑ i : Fin k, r⁻¹ ^ 3 * A (Pq i)) ≤ ε ∧
      r⁻¹ ^ 4 * A Eq ≤ ε ∧ r⁻¹ ^ 2 * A Dq ≤ ε ∧
      (k = Module.finrank ℝ E → IntegrableOn Fq B ∧ r⁻¹ ^ 4 * A Fq ≤ ε) :=
  IsStrongSplittingMap.almostRadial_homogeneous_estimates hy hss hst hS hK hg ha hTb hflow hε hsmall
    hα hanchor
end RicciFlow.Bamler.Structure
end
end

-- SK5: Prop13.19 (proves, port)
--   from `RicciFlow.Bamler.Structure.AlmostRadialStrongExtension`
section
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Analysis.Heat.Evolving
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.Bamler.Structure
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance skI5_11 : MeasurableSpace M := borel M
private local instance skI5_12 : BorelSpace M := ⟨rfl⟩
/-- Ledger `Prop13.19` (almost-radial splitting extension; port 4e063442d). Restates the type of (in
`RicciFlow.Bamler.Structure`) `IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_Prop13_19
    {J : RealTimeInterval} {S : SolutionOn (I := I) (M := M) J} {K : KernelFunction M}
    {a b δ r Y A ε β ℓ ζ τ : ℝ} {p₀ p₁ : SlabPoint M a b}
    {k : ℕ} {y : Fin k → ℝ → M → ℝ}
    (hy : IsStrongSplittingMap S.base.metric K p₀.2.1 δ r p₀.1 y)
    (hss : IsAlmostSelfsimilar S K p₀.2.1 δ r p₀.1)
    (hst : IsAlmostStatic S K p₀.2.1 δ r p₀.1)
    (hS : IsSolutionOn S) (hK : IsEvolvingHeatKernel S.base.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.base.metric a b)
    (ha : a ≤ splittingStart p₀.2.1 δ r) (hflow : Ioo a p₀.2.1 ⊆ J.regular)
    (hε : 0 < ε) (hβ : 0 < β)
    (hβcap : β ≤ splittingExtensionScaleFactor (Module.finrank ℝ E)
      (splittingExtensionWeakTolerance ε))
    (hℓ : ℓ ∈ Ioo (0 : ℝ) 1) (hζ : 0 < ζ)
    (hsmall : δ ≤ splittingExtensionThreshold (Module.finrank ℝ E) Y A ε ℓ β ζ)
    (hanchor : -Y ≤ pointedNashEntropy S.base.metric K (p₀.2.1 - r ^ 2) p₀.2.1 p₀.1)
    (hbefore : p₁.2.1 ≤ p₀.2.1 - ε * r ^ 2)
    (hτrange : τ ∈ Icc (ζ * (ℓ * r) ^ 2)
      ((ℓ * r) ^ 2 / (8 * (Module.finrank ℝ E : ℝ)))) :
    let ho := splitting_time_order (T := p₀.2.1) hss.epsilon_pos hss.epsilon_lt_one hss.radius_pos
    letI : PreconnectedSpace M :=
      hK.preconnectedSpace ((ha.trans_lt (ho.1.trans ho.2)).trans_le p₀.2.2.2)
    p₁ ∈ transportBall S.base.metric K hK p₀ (A * r) →
    let q := almostRadialPotential S.base.metric K p₀.2.1 r p₀.1 y
    (ℓ * r) ^ 2 ≤ τ⁻¹ * ∫ t in (p₁.2.1 - 2 * τ)..(p₁.2.1 - τ),
      ∫ x, max (q t x) 0 ∂conjugateKernelMeasure S.base.metric K p₁.2.1 p₁.1 t →
    ∃ v : Fin (k + 1) → ℝ → M → ℝ,
      IsStrongSplittingMap S.base.metric K p₁.2.1 ε (β * (ℓ * r)) p₁.1 v :=
  IsStrongSplittingMap.exists_strongSplittingMap_succ_of_almostRadial hy hss hst hS hK hg ha hflow
    hε hβ hβcap hℓ hζ hsmall hanchor hbefore hτrange
end RicciFlow.Bamler.Structure
end
end

-- SK5: T3.CodimTwoBadRowSource (proves, port)
--   from `RicciFlow.Bamler.Structure.CodimTwoBadRowSource`
section
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open RicciFlow.Bamler.Entropy Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff ENNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ} {Y : ℝ}
/-- Ledger `T3.CodimTwoBadRowSource`: the 𝔽-limit of bad-row kernel-slab pairs, no children
(70586b0a6). Restates the type of (in `RicciFlow.Bamler.Structure`) `exists_badRowSlabPair_limit`
over the `SK` nodes. -/
theorem _root_.RicciFlow.Bamler.Skeleton.SK.proof_T3_BadRowSlabLimit [NeZero (Module.finrank ℝ E)]
    (X : ℕ → CodimTwoBadRowGen.{u} E n Y)
    (hlim : Tendsto (fun i => (X i).tolerance) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ R : MetricFlowPair.{u} (Iic (0 : ℝ)), R.times = Iic 0 ∧ R.flow.IsFutureContinuous ∧
        (∀ J ⊆ Iic (0 : ℝ),
          R.CompactnessBounds J (bamlerHn (Module.finrank ℝ E)) 0 (fun _ => 1) 1) ∧
        R.HasSingletonSlice 0 ∧
        ∃ C : MetricFlow.Correspondence.{u, u}
            (fun o => (varyingFamily
              (I := fun k => Icc (X (φ k)).shiftStart 0)
              (fun k => (X (φ k)).slabPair) R o).flow) (Iic (0 : ℝ)),
          (∀ t, CompleteSpace (C.Space t)) ∧ (∀ t, TopologicalSpace.SeparableSpace (C.Space t)) ∧
          ConvergesWithinOnCompacts (varyingFamily
              (I := fun k => Icc (X (φ k)).shiftStart 0)
              (fun k => (X (φ k)).slabPair) R) C ∅ :=
  exists_badRowSlabPair_limit X hlim
end RicciFlow.Bamler.Structure
end
end
