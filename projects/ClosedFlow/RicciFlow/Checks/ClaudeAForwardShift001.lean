/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredForwardExtensionShiftedProof

/-! Check: the forward static extension by pseudolocality at an earlier time, and its
re-proved consumers. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Matrix
open RicciFlow.Analysis.Manifold.Coarea RicciFlow.Geometry.Operator
open RicciFlow.Geometry.ModelChange
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.Bamler.Structure

attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected

#print axioms ClosedUnitRicciSource.curvature_le_of_shiftedInitialGeometry
#print axioms centredForwardStaticExtension''_of_children
#print axioms centredSplitStaticPastFiberLimit_of_shifted
#print axioms centredSplitStaticFiberLimit_of_children''
#print axioms centredSplitStaticLimit_of_three_children''
#print axioms centredSplitStaticLimit_of_shifted_children

end RicciFlow.Bamler.Structure
