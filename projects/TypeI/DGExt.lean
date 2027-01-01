module

public import DGExt.Analysis.Gaussian.Hermite
public import DGExt.Analysis.Measure.GromovProkhorov.Basic
public import DGExt.Analysis.Measure.GromovProkhorov.Defs
public import DGExt.Analysis.Measure.GromovProkhorov.Separates
public import DGExt.Analysis.Measure.Wasserstein.Basic
public import DGExt.Analysis.Measure.Wasserstein.Defs
public import DGExt.Analysis.Measure.Wasserstein.HnCenter
public import DGExt.Analysis.Measure.Wasserstein.Variance
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Basic
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Classical
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Critical
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Energy
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Strong
public import DGExt.Analysis.Parabolic.ForwardHeatGalerkin.Subsequence
public import DGExt.Analysis.TimeInterval.Genuine
public import DGExt.Geometry.Curvature.WarpedProduct.CylinderScalar
public import DGExt.Geometry.Curvature.WarpedProduct.DoublyWarped
public import DGExt.Geometry.Flow.RicciFlow.Entropy.Nash.Defs
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.CurvatureMax
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.MaximalTime
public import DGExt.Geometry.Flow.RicciFlow.Extension.Maximal.SingularityType
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Basic
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Defs
public import DGExt.Geometry.Flow.RicciFlow.HeatKernel.Examples
public import DGExt.Geometry.Flow.RicciFlow.Linearized.AndersonChow
public import DGExt.Geometry.Flow.RicciFlow.Linearized.AndersonChowFull
public import DGExt.Geometry.Flow.RicciFlow.Linearized.BrendleCor52
public import DGExt.Geometry.Flow.RicciFlow.Linearized.LieDerivative
public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Basic
public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Correspondence
public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Defs
public import DGExt.Geometry.Flow.RicciFlow.MetricFlow.Tangent
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.BlowUp
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Construction
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Defs
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.Equivalence
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Bryant.ODE
public import DGExt.Geometry.Flow.RicciFlow.Soliton.Steady
public import DGExt.Geometry.Flow.RicciFlow.Stability.Comparison
public import DGExt.Geometry.Flow.RicciFlow.Stability.Spacetime
public import DGExt.Geometry.Flow.RicciFlow.Stability.Witness
public import DGExt.Geometry.Metric.SpaceOfMetrics.Baire
public import DGExt.Geometry.Metric.SpaceOfMetrics.Basic
public import DGExt.Geometry.Metric.SpaceOfMetrics.Defs
public import DGExt.Geometry.Sphere.Harmonics

/-!
# `DGExt`: General differential-geometry extensions

Flat root aggregate importing every module in `DGExt/`. Moving any module here into
`DifferentialGeometry` later requires only renaming the `DGExt.` prefix to
`DifferentialGeometry.`.
-/
