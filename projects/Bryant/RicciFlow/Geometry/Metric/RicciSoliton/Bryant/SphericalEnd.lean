/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.OrbifoldEstimates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.OrbifoldSphericalFlow
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedOpenExhaustion

/-! # The spherical-end theorem for four-dimensional steady singularity models

For one unquotiented metric cylinder tangent, the following public statements
give the geometric conclusions in the smooth and isolated-orbifold settings.

* `BryantBlueprint.SmoothCylindricalModel.sphericalEnd_with_sharp_estimates`
  gives the normalized potential chart, smooth round limit, sharp volume and area
  estimates, and covariant derivative bounds.
* `BryantOrbifold.CylindricalModel.sphericalEnd_with_sharp_estimates` also
  supplies regularity of every point and the volume bound on the original orbifold.
* `BryantBlueprint.SmoothCylindricalModel.pointed_smooth_cylinder_limit` and
  `BryantOrbifold.CylindricalModel.pointed_smooth_cylinder_limit` give pointed
  smooth convergence of the rescaled canonical flows along every escaping sequence
  with scalar calibration approaching 3/2, on compact time windows in [0, 1).

The singularity-model hypotheses are specified by the closed-flow blowup and its
metric and heat presentation in `CylindricalSourceData`. The round-slice condition
at the seed specifies metric distances. It imposes no curvature sign.
-/
