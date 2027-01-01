/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowGlueCenterFieldsEquicontProof

/-! Check: equicontinuity of the local atlas maps (`LimitRowGlueCenterFieldsEquicontStatement`)
and its generic helpers. -/

set_option autoImplicit false

#print axioms RicciFlow.Bamler.Structure.limitRowGlueCenterFieldsEquicont
#print axioms RicciFlow.Analysis.Manifold.riemannianEDistOf_le_of_pullbackMetric_segment
#print axioms RicciFlow.Analysis.Manifold.bilin_apply_self_le_of_unit
#print axioms RicciFlow.Analysis.Manifold.continuousOn_bilin_of_basis
