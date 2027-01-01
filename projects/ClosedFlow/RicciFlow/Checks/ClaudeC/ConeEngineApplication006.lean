/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Checks.ClaudeC.ConeEngineApplication005
import RicciFlow.Bamler.Structure.ConeLimitEngineChildren
import RicciFlow.Bamler.Structure.WorkingAssumptionThree

/-! # Application 006: the h17 slot from Prop 17.3, codimension two and the engine children

Application 005 supplies `BamlerUnitSplitStaticStatement E N`, the first
argument `h17` of `eventually_closed_curvature_of_compact_model_tests`, from
`WorkingAssumptionStatement E 3` and `SplitConeLimitStatement E 1 2 3`. Here
both inputs are replaced by their proved reductions:

* `workingAssumptionThree_of_prop173` (Chat A, TeX line 6034): the working
  assumption at `Δ = 3` from `Prop173Statement` and
  `EpsRegCodimTwoDomainStatement`;
* `splitConeLimitStatement_of_children` (Chat C, with `1 + 3 = 4`): the cone
  layer from the time-shift child and the almost-cone child over the actual
  `𝔽`-limit. The F-limit itself is proved.

The remaining hypotheses are exactly those four Props, all in the common
larger universe.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry RicciFlow.Bamler.Structure
open scoped Manifold ContDiff
universe u uE
namespace RicciFlow.VolumeDichotomy

/-- The receiving h17 slot from Prop 17.3, the domain-correct codimension-two
ε-regularity, and the two open children of the cone-limit engine. -/
theorem bamlerUnitSplitStaticStatement_of_prop173_coneChildren
    {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
    [T2Space N]
    (h173 : Prop173Statement.{max u uE} E)
    (hCodim2 : EpsRegCodimTwoDomainStatement.{max u uE} E)
    (hshift : SplitConeLimitTimeShiftStatement.{max u uE} E 1 2 3)
    (hcone : SplitConeLimitOfPairLimitStatement.{max u uE} E 1 2 3) :
    BamlerUnitSplitStaticStatement E N := by
  intro _ _ hdim
  exact bamlerUnitSplitStaticStatement_of_splitConeLimit
    (workingAssumptionThree_of_prop173 hdim h173 hCodim2)
    (splitConeLimitStatement_of_children rfl hshift hcone) hdim

end RicciFlow.VolumeDichotomy
