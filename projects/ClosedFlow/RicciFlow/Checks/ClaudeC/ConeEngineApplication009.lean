/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.ConeEngineApplication008
import RicciFlow.Bamler.Structure.CodimTwoFrontierGeneric

/-! # Application 009: the h17 slot over geometric children only

Application 008 with the hypothesis `EpsRegCodimTwoDomainStatement E` replaced
by Lane A's transport-free codimension-two frontier
`epsRegCodimTwoDomain_frontierGen` (Lane A, 9cc27625c). Its three generic children
are `CodimTwoFlatLimitScalarStatementGen E 4`, `CodimTwoConeSliceLimitStatementGen E 4`
and `CodimTwoHalfSpaceDegreeStatementGen E 4`. The remaining hypotheses are
`Prop173Statement E`, those three, and the four row-maximal almost-cone steps at
`(k, m, Δ) = (1, 2, 3)`.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy

/-- The receiving h17 slot from Prop 17.3, the three generic codimension-two
children and the four row-maximal almost-cone steps. -/
theorem bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowAlmostConeSteps
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : Prop173Statement.{max u uE} E)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{max u uE} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{max u uE} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{max u uE} E 4)
    (hmax : RowMaximalStaticSliceStatement.{max u uE} E 1 3)
    (hrad : RadialIdentitiesStatement.{max u uE} E 1)
    (hshell : RowProperShellsStatement.{max u uE} E 1 3)
    (hcone : HessianConeStructureStatement.{max u uE} E 1 2) :
    BamlerUnitSplitStaticStatement E N := by
  intro _ _ hdim
  exact bamlerUnitSplitStaticStatement_of_prop173_rowAlmostConeSteps h173
    (epsRegCodimTwoDomain_frontierGen hdim hFlatG hConeLimG hDegG) hmax hrad hshell hcone hdim

end RicciFlow.VolumeDichotomy
