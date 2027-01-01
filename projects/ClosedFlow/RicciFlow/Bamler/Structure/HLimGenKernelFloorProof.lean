/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.HLimGenPoleMass
import RicciFlow.Bamler.Structure.HLimGenKernelHarnack

/-! # hLim general-`n` port, row 9: the chart kernel floor, proved in every dimension

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Lem_improve_rrm_10`
(TeX lines 7104–7121). Plan `the project notes`, §2 row 9.

* `centredChartKernelFloorGen n`: `CentredChartKernelFloorStatementGen E n`, from the glue
  `centredChartKernelFloorGen_of_children` over the two proved Gen children
  `centredChartPoleMassGen n` and `centredChartKernelHarnackGen n`;
* the n=4 corollaries `centredChartKernelFloor_of_gen_four`,
  `centredChartPoleMass_of_gen_four`, `centredChartKernelHarnack_of_gen_four` (through the
  `_four` bridges of `HLimGenKernelFloor.lean`).

No child is posited. The n=4 files are unchanged.
-/

set_option autoImplicit false

universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The chart kernel floor in dimension `n`**, proved for every `n`. -/
theorem centredChartKernelFloorGen (n : ℕ) : CentredChartKernelFloorStatementGen.{u} E n :=
  centredChartKernelFloorGen_of_children (centredChartPoleMassGen n)
    (centredChartKernelHarnackGen n)

/-- At `n = 4` the Gen proof gives `CentredChartKernelFloorStatement`. -/
theorem centredChartKernelFloor_of_gen_four : CentredChartKernelFloorStatement.{u} E :=
  centredChartKernelFloorStatementGen_four.mp (centredChartKernelFloorGen 4)

/-- At `n = 4` the Gen proof gives `CentredChartPoleMassStatement`. -/
theorem centredChartPoleMass_of_gen_four : CentredChartPoleMassStatement.{u} E :=
  centredChartPoleMassStatementGen_four.mp (centredChartPoleMassGen 4)

/-- At `n = 4` the Gen proof gives `CentredChartKernelHarnackStatement`. -/
theorem centredChartKernelHarnack_of_gen_four : CentredChartKernelHarnackStatement.{u} E :=
  centredChartKernelHarnackStatementGen_four.mp (centredChartKernelHarnackGen 4)

end RicciFlow.Bamler.Structure
