/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Cor172Chain
import RicciFlow.Bamler.Structure.Prop17ConeEngineAssembly
import RicciFlow.Bamler.Structure.ConeLimitEngineTimeShift
import RicciFlow.Bamler.Structure.ConeLimitAlmostCone

/-! # The `Δ = 3` bootstrap of the Proposition 17.1 reduction, dimension four

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_reg_codim_4` from
`Prop_eps_reg_codim_4_weaker` (lines 6011–6044), the step at lines 6029–6043: under the
working assumption at `Δ = 3`, `Thm_limit_from_almost_cone` applies to the oriented,
selfsimilar, static, one-split counterexample rows.

**Headline.** `coneChartsOfWorkingAssumptionThree_of_pairLimit` proves
`ConeChartsOfWorkingAssumptionThreeStatement` (frozen in `Cor172Chain`) over one child,
Chat C's almost-cone statement `SplitConeLimitOfPairLimitStatement ℝ⁴ 1 2 3`
(`Thm_limit_from_almost_cone` over the actual `𝔽`-limit, line 5742). The time
normalization (`splitConeLimitTimeShift`) and the `𝔽`-limit of the kernel-slab pairs
(`exists_kernelSlabPair_limit`) are proved. `coneChartsOfWorkingAssumptionThree_of_rowChildren`
gives the same over Chat C's four revised sub-statements.

**Route.** The cone layer with `k = 1` gives the uniform one-coordinate static unit radius
bound (`unitOneSplitStaticRadiusBound_of_splitConeLimit`: link area `≤ 4π e^W < 4π`
contradicts the area bound of unit-curvature orientable surfaces). Under that bound no
counterexample row with tolerance below the threshold exists, so the cone-chart producer
holds vacuously (`coneChartsProduction_of_unitRadiusBound`).

**Faithfulness.** `coneChartsOfWorkingAssumptionThree_iff` shows that the frozen statement
is equivalent to "the working assumption at `Δ = 3` gives the unit radius bound for every
entropy budget": the producer is never used to build charts beyond this contradiction.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped Topology
universe u uE
namespace RicciFlow.Bamler.Structure

/-- **Vacuity of the cone-chart producer under the unit radius bound.** If every entropy
budget has a uniform one-coordinate static unit radius bound, then a sequence of
counterexamples with tolerances tending to zero has a row below the threshold, which
contradicts its own `bad_radius`; so the producer holds outright. -/
theorem coneChartsProduction_of_unitRadiusBound {E : Type uE} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (h : ∀ A : ℝ, UnitOneSplitStaticRadiusBound.{u} E A) :
    UnitOneSplitStaticOrientedConeChartsProduction.{u} E := by
  intro _ A' _ Y _ _ htol _
  obtain ⟨η₀, hη₀, hb⟩ := h A'
  obtain ⟨i, hi⟩ := (htol.eventually (Iic_mem_nhds hη₀)).exists
  have hr := hb (Y i).tolerance ⟨(Y i).positive, hi⟩ (Y i).source (Y i).kernel_start_before
    (Y i).entropy_lower (Y i).split (Y i).static
  exact absurd (Y i).bad_radius (not_lt.mpr hr)

/-- **Faithfulness check.** The frozen bootstrap statement is equivalent to: the working
assumption at `Δ = 3` on closed unit sources over `ℝ⁴` gives the uniform one-coordinate
static unit radius bound for every entropy budget. The backward direction is the
vacuity lemma; the forward one is the proved link-mass contradiction
`unitOneSplitStaticRadiusBound_of_oriented_cone_charts_production`. -/
theorem coneChartsOfWorkingAssumptionThree_iff :
    ConeChartsOfWorkingAssumptionThreeStatement.{u} ↔
      (WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin 4)) 3 →
        ∀ A : ℝ, UnitOneSplitStaticRadiusBound.{u} (EuclideanSpace ℝ (Fin 4)) A) := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  constructor
  · intro h hW A
    exact unitOneSplitStaticRadiusBound_of_oriented_cone_charts_production hdim (h hW) A
  · intro h hW
    exact coneChartsProduction_of_unitRadiusBound (h hW)

/-- **Headline: the `Δ = 3` bootstrap over Chat C's almost-cone child.**
`RF-30-arxiv-2.tex` lines 6029–6043. The time normalization and the `𝔽`-limit are proved
(`splitConeLimitStatement_of_children`, `splitConeLimitTimeShift`); the cone layer with
`k = 1` and the working assumption at `Δ = 3` give the unit radius bound
(`unitOneSplitStaticRadiusBound_of_splitConeLimit`), and the producer is then vacuous. -/
theorem coneChartsOfWorkingAssumptionThree_of_pairLimit
    (hcone : SplitConeLimitOfPairLimitStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 2 3) :
    ConeChartsOfWorkingAssumptionThreeStatement.{u} := by
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 4 := finrank_euclideanSpace_fin
  intro hW
  exact coneChartsProduction_of_unitRadiusBound fun A =>
    unitOneSplitStaticRadiusBound_of_splitConeLimit hdim hW
      (splitConeLimitStatement_of_children rfl splitConeLimitTimeShift hcone) A

/-- **The `Δ = 3` bootstrap over Chat C's four revised almost-cone sub-statements** at
`(k, m, Δ) = (1, 2, 3)` (`splitConeLimitOfPairLimit_of_rowChildren`). -/
theorem coneChartsOfWorkingAssumptionThree_of_rowChildren
    (hmax : RowMaximalStaticSliceStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hrad : RadialIdentitiesStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1)
    (hshell : RowProperShellsStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 3)
    (hhess : HessianConeStructureStatement.{u} (EuclideanSpace ℝ (Fin 4)) 1 2) :
    ConeChartsOfWorkingAssumptionThreeStatement.{u} :=
  coneChartsOfWorkingAssumptionThree_of_pairLimit
    (splitConeLimitOfPairLimit_of_rowChildren hmax hrad hshell hhess)

end RicciFlow.Bamler.Structure
