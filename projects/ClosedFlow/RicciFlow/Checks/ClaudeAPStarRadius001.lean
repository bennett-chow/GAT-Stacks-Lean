/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredChartFamilyPStarRadiusProof

/-! Axiom audit (Claude A): `CentredChartFamilyPStarRadiusStatement` over the open children
(α1) `CentredLimitPoleKernelBoundStatement`, (α2) `CentredRowPoleKernelBoundStatement`, and the
proved (α3) `centredPoleHalfShift_wasserstein_le`. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.centredChartFamilyPStarRadius_of_children
#print axioms RicciFlow.Bamler.Structure.centredChartFamilyPStarRadius_of_children
#check @RicciFlow.Bamler.Structure.centredPoleHalfShift_wasserstein_le
#print axioms RicciFlow.Bamler.Structure.centredPoleHalfShift_wasserstein_le
