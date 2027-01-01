/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CentredPastFlatChartsInjectiveProof

/-! Axiom audit (Claude A): `Γ = 1` for the past flat developing charts
(`CentredPastFlatChartsInjectiveProof.lean`): the proved open-image clause and the assembly
over the injectivity child. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.isOpen_image_of_mfderiv_injective
#print axioms RicciFlow.Bamler.Structure.FlatWindowConverges.eventually_mfderiv_injective
#print axioms RicciFlow.Bamler.Structure.CentredDevelopingCharts.eventually_isOpen_image_ball
#print axioms RicciFlow.Bamler.Structure.centredPastFlatChartsInjective_of_injOn
