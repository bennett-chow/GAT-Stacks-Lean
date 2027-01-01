/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ScalarLandau
import RicciFlow.Bamler.Structure.CurvDerivGeodesicJetGeodesic
import RicciFlow.Bamler.Structure.CurvDerivGeodesicJetParallel
import RicciFlow.Bamler.Structure.CurvDerivNormLeOfUnitEval

/-! # Interpolation for curvature derivatives, proved

`rowCurvatureInterpolation` proves Lane A's frozen `RowCurvatureInterpolationStatement E`
(`CentredPastFlatUnderFloorProof.lean`) with no hypotheses, filling the three children of
`rowCurvatureInterpolation_of_children`: the scalar Landau inequality, the curvature jet along a
geodesic with a parallel frame (over its proved geodesic and parallel-transport children), and
the norm bound from unit evaluations.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The curvature jet along a geodesic with a parallel frame**, proved. -/
theorem curvDerivGeodesicJet : CurvDerivGeodesicJetStatement.{u} E :=
  curvDerivGeodesicJet_of_parallel curvDerivGeodesicJetParallel

/-- **Interpolation for curvature derivatives**, proved. -/
theorem rowCurvatureInterpolation : RowCurvatureInterpolationStatement.{u} E :=
  rowCurvatureInterpolation_of_children scalarLandauStatement curvDerivGeodesicJet
    curvDerivNormLeOfUnitEval

end RicciFlow.Bamler.Structure
