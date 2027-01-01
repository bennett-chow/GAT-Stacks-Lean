/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.ConeEngineApplication006
import RicciFlow.Bamler.Structure.ConeLimitEngineTimeShift
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone

/-! # Application 007: the h17 slot down to Prop 17.3, codimension two and four cone steps

**DEPRECATED (2026-11-28): superseded by application 008**
(`bamlerUnitSplitStaticStatement_of_prop173_rowAlmostConeSteps`). This application uses the
superseded `MaximalStaticSliceStatement` and `ProperShellsStatement` (REVISE: false; see
the project notes). It remains a valid implication.

The time-shift child (`splitConeLimitTimeShift`) and the `𝔽`-limit are proved.
The almost-cone child is closed over its four sub-statements
(`splitConeLimitOfPairLimit_of_children`). The remaining hypotheses of the
receiving h17 slot are exactly `Prop173Statement E`,
`EpsRegCodimTwoDomainStatement E`, and, at `(k, m, Δ) = (1, 2, 3)`, the
maximal static slice, the radial identities, link compactness and the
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
theorem bamlerUnitSplitStaticStatement_of_prop173_almostConeSteps
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : Prop173Statement.{max u uE} E)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{max u uE} E)
    (hmax : MaximalStaticSliceStatement.{max u uE} E 1 3)
    (hrad : RadialIdentitiesStatement.{max u uE} E 1)
    (hshell : ProperShellsStatement.{max u uE} E 1 3)
    (hcone : HessianConeStructureStatement.{max u uE} E 1 2) :
    BamlerUnitSplitStaticStatement E N :=
  bamlerUnitSplitStaticStatement_of_prop173_coneChildren h173 hCodim2 splitConeLimitTimeShift
    (splitConeLimitOfPairLimit_of_children hmax hrad hshell hcone)

end RicciFlow.VolumeDichotomy
