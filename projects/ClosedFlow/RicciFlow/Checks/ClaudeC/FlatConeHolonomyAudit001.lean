/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.FlatConeHolonomy

/-! Audit: the holonomy child `FlatConeDevelopmentLinkLengthStatement` (Lane C). The generic
holonomy lemma and the cone sector geometry are proved outright; the link-length child rests
only on the named `ArcLengthCircleStatement` binder. The axioms below must be the standard three
only (no `sorryAx`). -/

set_option autoImplicit false

open RicciFlow.Analysis.Manifold RicciFlow.Bamler.Structure

#check @FlatConeDevelopmentLinkLengthStatement
#check @two_pi_le_of_flatConeDevelopment
#check @nConeSectorGeometryGen
#check @flatConeDevelopmentLinkLength_of_children
#check @flatConeDevelopmentLinkLength_of_arcLength
#check @lemWeakBckwdsPseudo_of_flatDevelopment
#print axioms flatCone_inner_of_norm_sq
#print axioms flatCone_surjective
#print axioms flatCone_deriv_identity
#print axioms flatCone_second_deriv
#print axioms two_pi_le_of_flatConeDevelopment
#print axioms nConeSectorGeometryGen
#print axioms flatConeDevelopmentLinkLength_of_children
#print axioms flatConeDevelopmentLinkLength_of_arcLength
#print axioms lemWeakBckwdsPseudo_of_flatDevelopment
