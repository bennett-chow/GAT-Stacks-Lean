/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1560RowBallSharpProof

/-! # Axiom audit: the sharp row-ball transfer of `Lem_tdrrm` (h) -/

set_option autoImplicit false

#print axioms
  RicciFlow.Geometry.CheegerGromovVolume.riemannianVolumeMeasure_image_le_of_locally_lipschitz
#print axioms RicciFlow.Geometry.CheegerGromovVolume.exists_one_add_pow_lt
#print axioms RicciFlow.Geometry.CheegerGromovVolume.BallChartTransfer.eventually_volume_le
#print axioms RicciFlow.Bamler.Structure.thm1560RowBallSharpTransfer_of_chartTransfer
