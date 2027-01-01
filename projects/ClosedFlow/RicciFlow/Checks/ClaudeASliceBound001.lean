/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.RowSliceRadialTestSliceBoundProof

/-! Axiom audit (Claude A): the slice bound of the tested radial integral, and the generic
closed-manifold bound it rests on. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.CheegerGromovCompactness
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Bamler.Transport
open scoped Manifold ContDiff Topology ENNReal

#print axioms RicciFlow.Bamler.Structure.rowSliceRadialTestSliceBound
#print axioms RicciFlow.Bamler.Structure.integral_radialTestGenerator_le
