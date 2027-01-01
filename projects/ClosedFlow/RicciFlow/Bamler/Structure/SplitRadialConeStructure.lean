/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.SplitRadialConeGradientCalculus
import RicciFlow.Bamler.Structure.SplitRadialConeBranchVolume
import RicciFlow.Analysis.Manifold.FlowPreservesFieldProof

/-! # The split radial cone structure, unconditionally

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(lines 5762–5776) and its proof (lines 5838–5850), with `k = n - 1`.

`splitRadialConeStructure` proves `SplitRadialConeStructureStatement n` for every `n` by
applying `splitRadialConeStructure_of_children` to the unconditional commuting-flow action
`commutingFlowAction` and the three children `gradientBracketVanishing`,
`gradientPairingDeriv` and `coneBranchVolume`.
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

/-- **The split radial cone structure** (`Thm_limit_from_almost_cone` with a `0`-dimensional
link), for every `n`, unconditionally. -/
theorem splitRadialConeStructure (n : ℕ) : SplitRadialConeStructureStatement.{u} n :=
  splitRadialConeStructure_of_children
    RicciFlow.Analysis.Manifold.FlowPreservesFieldProof.commutingFlowAction
    SplitRadialCone.gradientBracketVanishing SplitRadialCone.gradientPairingDeriv
    SplitRadialCone.coneBranchVolume

end RicciFlow.Bamler.Structure
