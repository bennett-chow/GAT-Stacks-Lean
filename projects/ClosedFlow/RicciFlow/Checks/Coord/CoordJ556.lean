/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1569SurvivorVolumeTransportProof

/-! # Axiom check J556: Theorem 15.69 child (iii), survivor volume transport, over a local child

`thm1569SurvivorVolumeTransport'_of_local` closes `Thm1569SurvivorVolumeTransportStatement'` over
`Thm1569SurvivorVolumeLocalStatement'`; the gluing lemma `map_measurableEquiv_eq_of_open_cover`
is unconditional.
-/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.map_measurableEquiv_eq_of_open_cover
#print axioms RicciFlow.Bamler.Structure.thm1569SurvivorVolumeTransport'_of_local
