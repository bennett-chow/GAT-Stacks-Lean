/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoSelfsimilarRescaling
import RicciFlow.Bamler.Structure.CodimTwoAlmostStatic
import RicciFlow.Bamler.Structure.ClosedPastThreeSplitRegularityNoExtension

/-! # Proposition 16.1 at the current frontier

Bamler III, arXiv:2009.03243v2, `Prop_eps_reg_codim_2` (TeX line 5862) and its
Corollary (line 5873). The proved children (scale normalization, selfsimilar
rescaling, the link count, the final-time pole argument) are discharged here; the
open inputs are the flat-limit scalar step (`Cl_eps_static`, lines 5910–5914),
the cone-slice limit (lines 5915–5935, 5950–5954), the half-space degree argument
(lines 5947–5976) and, for a general model `E`, the model transport. This file is
a composition only.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Prop 16.1, canonical frame, current frontier.** -/
theorem canonicalCodimTwoRegularity_frontier {n : ℕ}
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} n)
    (hConeLim : CodimTwoConeSliceLimitStatement.{u} n)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} n) :
    CanonicalCodimTwoRegularity.{u} n :=
  canonicalCodimTwoRegularity_of_geometric_children (codimTwoAlmostStatic_of_children hFlat)
    (codimTwoStaticConeContradiction_of_children (codimTwoSelfsimilarRescaling n) hConeLim hDeg)

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **`Prop_eps_reg_codim_2` on closed unit sources, current frontier.** -/
theorem epsRegCodimTwoDomain_frontier (hdim : Module.finrank ℝ E = 4)
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} 4)
    (hConeLim : CodimTwoConeSliceLimitStatement.{u} 4)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} 4) :
    EpsRegCodimTwoDomainStatement.{u} E :=
  epsRegCodimTwoDomain_of_children' hdim hTransport (codimTwoAlmostStatic_of_children hFlat)
    (codimTwoStaticConeContradiction_of_children (codimTwoSelfsimilarRescaling 4) hConeLim hDeg)

/-- **Working assumption at `Δ = 2`, current frontier.** -/
theorem workingAssumptionTwo_frontier (hdim : Module.finrank ℝ E = 4)
    (hTransport : CodimTwoModelTransportStatement.{u} E 4)
    (hFlat : CodimTwoFlatLimitScalarStatement.{u} 4)
    (hConeLim : CodimTwoConeSliceLimitStatement.{u} 4)
    (hDeg : CodimTwoHalfSpaceDegreeStatement.{u} 4) :
    WorkingAssumptionStatement.{u} E 2 :=
  workingAssumptionTwo_of_children
    (epsRegCodimTwoDomain_frontier hdim hTransport hFlat hConeLim hDeg)

end RicciFlow.Bamler.Structure
