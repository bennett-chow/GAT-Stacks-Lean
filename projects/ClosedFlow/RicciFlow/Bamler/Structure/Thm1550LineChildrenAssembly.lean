/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLineConstancyLineChildren
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofD
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofE
import RicciFlow.Bamler.Structure.Thm1550LineChildrenProofG

/-! # Theorem 15.50 (v) over its five line leaves

Bamler III, arXiv:2009.03243v2, Theorem 15.50 (v). The five line children of
`thm1550EntropyLineConstancy_of_lineChildren` are proved in `Thm1550LineChildrenProofA.lean`
to `Thm1550LineChildrenProofG.lean` over five leaves:

* `Thm1550LineTruncSliceMeasurableStatement` (A): lag measurability, weight `η_r`;
* `Thm1550LineDeltaSliceMeasurableStatement` (F): lag measurability, weight `1`;
* `Thm1550LineEntropyIntegrableStatement` (C): integrability of the entropy density;
* `Thm1550LineKernelChainRuleStatement` (D): `∂_s K(x_s; y) = ∇_{x₁}K · ∇y∞_l(x_s)`;
* `Thm1550LineTruncSlopeDerivStatement` (E): the derivative bound of the slice integral.

`thm1550EntropyLineConstancy_of_lineLeaves` is conditional on these five. -/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.50 (v) over its five line leaves.** -/
theorem thm1550EntropyLineConstancy_of_lineLeaves {n Δ k : ℕ}
    (hMη : Thm1550LineTruncSliceMeasurableStatement.{u} E k)
    (hM1 : Thm1550LineDeltaSliceMeasurableStatement.{u} E k)
    (hEnt : Thm1550LineEntropyIntegrableStatement.{u} E k)
    (hCR : Thm1550LineKernelChainRuleStatement.{u} E k)
    (hSD : Thm1550LineTruncSlopeDerivStatement.{u} E k) :
    Thm1550EntropyLineConstancyStatement.{u} E n Δ k :=
  thm1550EntropyLineConstancy_of_lineChildren (thm1550LineTruncIntegrable_of_measurable hMη)
    (thm1550LineTruncDeltaLimit_of_children (thm1550LineDeltaMeasurable_of_slice hM1) hEnt)
    (thm1550LineTruncCutoffLimit_of_measurable hMη (thm1550LineSliceIntegrandMeasurable_proved k))
    (thm1550LineKernelDeriv_of_chainRule hCR) (thm1550LineTruncSlope_of_deriv hSD)

end RicciFlow.Bamler.Structure
