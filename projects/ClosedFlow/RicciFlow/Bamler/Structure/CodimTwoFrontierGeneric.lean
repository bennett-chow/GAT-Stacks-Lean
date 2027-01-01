/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoAlmostStaticGeneric
import RicciFlow.Bamler.Structure.CodimTwoStaticConeGeneric
import RicciFlow.Bamler.Structure.CodimTwoFrontier

/-! # Proposition 16.1 at the current frontier, generic model, no model transport

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_2` (TeX line 5862) and its
Corollary (line 5873). In the model-generic frame the open inputs are the three
geometric children (flat-limit scalar step, cone-slice limit, half-space degree)
stated for the model `E` itself, so `CodimTwoModelTransportStatement` is not used.
At `E = ℝⁿ` the generic children are the canonical ones
(`codimTwoFlatLimitScalarStatementGen_euclidean_iff`,
`codimTwoConeSliceLimitStatementGen_euclidean_iff`,
`codimTwoHalfSpaceDegreeStatementGen_euclidean_iff`). This file is a composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Prop 16.1 in the model `E`, current frontier.** -/
theorem canonicalCodimTwoRegularityGen_frontier {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E n)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E n) :
    CanonicalCodimTwoRegularityGen.{u} E n :=
  canonicalCodimTwoRegularityGen_of_children hdim (codimTwoAlmostStaticGen_of_children hFlatG)
    (codimTwoStaticConeContradictionGen_of_open_children hConeLimG hDegG)

/-- **`NativeCodimTwoRegularity E`, current frontier**, without model transport. -/
theorem nativeCodimTwoRegularity_frontierGen {n : ℕ} (hdim : Module.finrank ℝ E = n)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E n)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E n) :
    NativeCodimTwoRegularity.{u} E :=
  nativeCodimTwoRegularity_of_gen hdim
    (canonicalCodimTwoRegularityGen_frontier hdim hFlatG hConeLimG hDegG)

/-- **`Prop_eps_reg_codim_2` on closed unit sources, current frontier, generic model.**
No model transport child. -/
theorem epsRegCodimTwoDomain_frontierGen (hdim : Module.finrank ℝ E = 4)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E 4) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  have : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  epsRegCodimTwoDomain_of_native'
    (nativeCodimTwoRegularity_frontierGen hdim hFlatG hConeLimG hDegG)

/-- **Working assumption at `Δ = 2`, current frontier, generic model.** -/
theorem workingAssumptionTwo_frontierGen (hdim : Module.finrank ℝ E = 4)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E 4) :
    WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children (epsRegCodimTwoDomain_frontierGen hdim hFlatG hConeLimG hDegG)

/-- The model transport child follows from the generic children at `E`: the canonical
hypothesis is not needed. -/
theorem codimTwoModelTransport_of_gen_children {n : ℕ}
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E n)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E n)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E n) :
    CodimTwoModelTransportStatement.{u} E n := fun hdim _ =>
  nativeCodimTwoRegularity_frontierGen hdim hFlatG hConeLimG hDegG

/-- The canonical frontier recovered from the generic one at `E = ℝⁿ`. -/
theorem canonicalCodimTwoRegularity_frontier_viaGen {n : ℕ}
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} n)
    (hConeLim : CodimTwoConeSliceLimitStatement.{u} n)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} n) :
    CanonicalCodimTwoRegularity.{u} n :=
  (canonicalCodimTwoRegularityGen_euclidean_iff n).mp
    (canonicalCodimTwoRegularityGen_frontier finrank_euclideanSpace_fin
      ((codimTwoFlatLimitScalarStatementGen_euclidean_iff n).mpr hFlat)
      ((codimTwoConeSliceLimitStatementGen_euclidean_iff n).mpr hConeLim)
      ((codimTwoHalfSpaceDegreeStatementGen_euclidean_iff n).mpr hDeg))

end RicciFlow.Bamler.Structure
