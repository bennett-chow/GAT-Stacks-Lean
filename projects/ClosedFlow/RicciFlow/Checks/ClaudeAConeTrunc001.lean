/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NConeSectorRowVertexProof
import RicciFlow.Bamler.Structure.NConeSectorFixedTruncationProof

/-! Axiom audit (Claude A): the cone sector row vertex estimate and the fixed truncation tests
of Proposition 17.3, dimension `n`. -/

set_option autoImplicit false

#check @RicciFlow.Bamler.Structure.nConeSectorRowVertexGen_proved
#print axioms RicciFlow.Bamler.Structure.nConeSectorRowVertexGen_proved
#print axioms RicciFlow.Bamler.Structure.eventually_measure_lt_of_tests
#print axioms RicciFlow.Bamler.Structure.nConeSectorMap_image_mem_nhds
#print axioms RicciFlow.Bamler.Structure.nSectorTransport_continuous
#print axioms RicciFlow.Bamler.Structure.lintegral_nSectorRowMeasure_eq
#print axioms RicciFlow.Bamler.Structure.setLIntegral_openSector_eq
#print axioms RicciFlow.Bamler.Structure.limitGaussian_image_le
#check @RicciFlow.Bamler.Structure.nConeSectorFixedTruncationGen_proved
#print axioms RicciFlow.Bamler.Structure.nConeSectorFixedTruncationGen_proved
#print axioms RicciFlow.Bamler.Structure.nConeSectorTruncationGen_proved
