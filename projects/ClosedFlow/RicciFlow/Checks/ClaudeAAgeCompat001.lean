/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoRegularSliceConeDataAtAgeCompatProof

/-! Axiom audit (Claude A): the regular slice at one age as a slice of glued maps, over the
data child, the gluing child and the two new children. -/

set_option autoImplicit false
noncomputable section
open Set Filter Metric Manifold DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy
open RicciFlow.Analysis.Calculus.Compactness
open Bamler Bamler.SmoothFlow Bamler.MetricFlowPair Bamler.MetricFlow
open Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal Topology

#print axioms RicciFlow.Bamler.Structure.CodimTwoSliceGlueIdentifyStatementGen
#print axioms RicciFlow.Bamler.Structure.CodimTwoRegularChartStaticExtendStatementGen
#print axioms RicciFlow.Bamler.Structure.codimTwoRegularSliceConeDataAtAgeCompat_of_children
#print axioms RicciFlow.Bamler.Structure.codimTwoConeRadialChartsAtAgeCompatGen_of_glue_children
