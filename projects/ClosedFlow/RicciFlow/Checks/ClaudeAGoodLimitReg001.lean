/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceGoodLimitRegularProof

/-! # Check: good limits of row points are regular

Axiom closure of the declarations of `RowSliceGoodLimitRegularProof`
(`RowSliceGoodLimitRegularStatement`, Bamler II Theorem 9.58).
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

#print axioms SplitStaticRows.curvatureRadius_le_limitRow
#print axioms rowSliceGoodLimitRegular
#print axioms rowSliceGoodLimitRegular_two_two
#print axioms rowSliceGoodLimitRegular_one_three
#print axioms rowSliceChartCore_two_two

end RicciFlow.Bamler.Structure
