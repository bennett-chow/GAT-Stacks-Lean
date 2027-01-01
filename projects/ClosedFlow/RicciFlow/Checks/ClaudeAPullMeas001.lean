/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.PullbackMetricTransferProof
import RicciFlow.Bamler.Structure.NConeSectorMeasureProof

/-! # Check: pullback metric transfer and the cone-sector measure identity

Statements and `#print axioms` for `pullbackMetricTransfer` (the proof of
`PullbackMetricTransferStatement`) and `nConeSectorMeasureGen_proved` (the proof of
`NConeSectorMeasureStatementGen E n`), with their helper lemmas.
-/

set_option autoImplicit false

open RicciFlow.Analysis.Manifold RicciFlow.Bamler.Structure

#check @pullbackMetricTransfer
#check @nConeSectorMeasureGen_proved

#print axioms abs_le_mul_norm_sq_of_quadratic
#print axioms pullbackMetricTransfer
#print axioms lintegral_cone_sector_eq
#print axioms nConeSectorMeasureGen_proved
