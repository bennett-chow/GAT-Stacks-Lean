/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.ConeEngineApplication007
import RicciFlow.Bamler.Structure.ConeLimitEngineTimeShift
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone

/-! # Application 008: the h17 slot over the revised (row-maximal) almost-cone steps

The time-shift child (`splitConeLimitTimeShift`) and the `𝔽`-limit are proved.
The almost-cone child is closed over its four sub-statements
(`splitConeLimitOfPairLimit_of_rowChildren`, revised 2026-11-28). The remaining hypotheses of the
receiving h17 slot are exactly `Prop173Statement E`,
`EpsRegCodimTwoDomainStatement E`, and, at `(k, m, Δ) = (1, 2, 3)`, the
row-maximal static slice, the radial identities, row link compactness and the
Hessian ⇒ cone step.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy

/-- The receiving h17 slot from Prop 17.3, codimension two and the four
almost-cone sub-statements. -/
theorem bamlerUnitSplitStaticStatement_of_prop173_rowAlmostConeSteps
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : Prop173Statement.{max u uE} E)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{max u uE} E)
    (hmax : RowMaximalStaticSliceStatement.{max u uE} E 1 3)
    (hrad : RadialIdentitiesStatement.{max u uE} E 1)
    (hshell : RowProperShellsStatement.{max u uE} E 1 3)
    (hcone : HessianConeStructureStatement.{max u uE} E 1 2) :
    BamlerUnitSplitStaticStatement E N :=
  bamlerUnitSplitStaticStatement_of_prop173_coneChildren h173 hCodim2 splitConeLimitTimeShift
    (splitConeLimitOfPairLimit_of_rowChildren hmax hrad hshell hcone)

end RicciFlow.VolumeDichotomy
