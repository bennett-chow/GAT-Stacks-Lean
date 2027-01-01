/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassGram
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassLoad

/-! # Uniform attained area from kernel mass, over the integration-by-parts child

Bamler III (arXiv:2009.03243v2), Proposition 17.3; good-fiber note,
"Set `S = G₁₁ + G₂₂`" through "`|K_t| ≥ κ = 2md² > 0`".

The good Gram times (`closedRowGramGoodTimes`) and the good derivative-load
times (`closedRowDerivativeLoadGoodTimes`) are proved. The remaining input is
`ClosedRowWeightedPushforwardDerivativeStatement`, integration by parts of the
Gram-weighted pushforward against the fields `X_j = (1 + S)⁻² Σ_a (adj G)_{ja} ∇ y_a`.
-/
set_option autoImplicit false
noncomputable section
universe u uE
namespace RicciFlow.Bamler.Structure

/-- The attained-area theorem from kernel mass, over the integration-by-parts bound
for the Gram-weighted pushforward. -/
theorem closedRowAttainedAreaOfKernelMass_of_ibp
    (hibp : ClosedRowWeightedPushforwardDerivativeStatement.{u, uE}) :
    ClosedRowAttainedAreaOfKernelMassStatement.{u, uE} :=
  closedRowAttainedAreaOfKernelMass_of_children closedRowGramGoodTimes
    closedRowDerivativeLoadGoodTimes hibp

end RicciFlow.Bamler.Structure
