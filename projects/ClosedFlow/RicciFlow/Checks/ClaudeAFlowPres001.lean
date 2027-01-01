/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.FlowPreservesFieldProof

/-! # Audit (Claude A): `FlowPreservesFieldStatement` and `CommutingFlowActionStatement` -/

set_option autoImplicit false

open RicciFlow.Analysis.Manifold

#print axioms FlowPreservesFieldProof.hasDerivAt_fderiv_flow_apply
#print axioms FlowPreservesFieldProof.hasDerivAt_pullback_field
#print axioms FlowPreservesFieldProof.flowPreservesField_apply
#print axioms FlowPreservesFieldProof.flowPreservesField
#print axioms FlowPreservesFieldProof.commutingFlowAction
#print axioms FlowPreservesFieldProof.commutingFlowAction₀
