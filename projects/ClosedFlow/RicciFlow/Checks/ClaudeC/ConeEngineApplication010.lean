/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.ConeEngineApplication009
import RicciFlow.Bamler.Structure.ConeLimitRowMaximalSlice

/-! # Application 010: the h17 slot with the row-maximal slice split into its children

Application 009 with `RowMaximalStaticSliceStatement E 1 3` replaced by its four
children through `rowMaximalStaticSlice_of_childrenWA` at `Δ = 3`. The tail child is
the working-assumption version `RowSliceTailWAStatement E 1 3`, which replaces the
circular `RowSliceTailStatement` (REVISE).
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy

/-- The receiving h17 slot from Prop 17.3, the three generic codimension-two
children, the four row-slice children and the three remaining almost-cone steps. -/
theorem bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowSliceChildren
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : Prop173Statement.{max u uE} E)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{max u uE} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{max u uE} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{max u uE} E 4)
    (hpres : RowSlicePresentationStatement.{max u uE} E 1 3)
    (hric : RowSliceRicciFlatStatement.{max u uE} E 1)
    (hsplit : RowSliceSplittingStatement.{max u uE} E 1)
    (htail : RowSliceTailWAStatement.{max u uE} E 1 3)
    (hrad : RadialIdentitiesStatement.{max u uE} E 1)
    (hshell : RowProperShellsStatement.{max u uE} E 1 3)
    (hcone : HessianConeStructureStatement.{max u uE} E 1 2) :
    BamlerUnitSplitStaticStatement E N :=
  bamlerUnitSplitStaticStatement_of_prop173_codimTwoGen_rowAlmostConeSteps h173 hFlatG
    hConeLimG hDegG (rowMaximalStaticSlice_of_childrenWA le_rfl hpres hric hsplit htail)
    hrad hshell hcone

end RicciFlow.VolumeDichotomy
