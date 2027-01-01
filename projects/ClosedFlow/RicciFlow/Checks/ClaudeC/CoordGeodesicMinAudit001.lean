/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.CoordGeodesicMin

/-! # PaperLean audit of short coordinate geodesics minimising

`coordGeodesicMinimizing_of_children` proves `CoordGeodesicMinimizingStatement` over the one
child `CoordNormalGaussStatement` (a hypothesis, not a `sorry`). PaperLean evidence only; the
official stages were not run, at the user's direction.
-/

open RicciFlow.Analysis.Manifold

#check @coordGeodesicMinimizing_of_children
#print CoordNormalGaussStatement
#print axioms coordGeodesicMinimizing_of_children
#print axioms coordGeodesicMinimizing_of_lower
#print axioms coordGeodesicLower_of_calibration
#print axioms coordGeodesicCalibration_of_normal
#print axioms coordEDist_geodesic_le
#print axioms le_coordEDist_of_calibration
#print axioms IsCoordGeodesic.speed_eq
