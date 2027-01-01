/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171StepThreeOrientedRowsChildren
import RicciFlow.Bamler.Structure.Prop171StepThreeAreaBoundChildren

/-! # `hStep` over its open leaves

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of `Prop_reg_codim_4`, the `Δ = 3`
cone contradiction (lines 6014–6043). The frozen `Prop171StaticConeStepThreeStatement`
(`Prop171OtherDimensionsStagedThree.lean`) is closed here over its four open leaves, all
dimension-generic (`∀ n ≥ 3`, `k = n - 3`):

* `OrientedRegularShiftedRowThreeStatement` (regular-pole shift and orientation double cover,
  lines 6016–6024, 7302; `Prop171StepThreeOrientedRowsChildren.lean`);
* `ScaledOrientedRowThreeStatement` (carrier-preserving selfsimilar-scale step, line 7302;
  same file);
* `ConeLinkThreeGaussianAreaStatement` (the Gaussian integral of the cone measure, lines
  6038–6043; `Prop171StepThreeAreaBoundChildren.lean`; its mass half is proved);
* `Prop171StepThreeAssemblyStatement` (the cone contradiction proper, lines 6029–6043;
  `Prop171StepThreeChildren.lean`).

Of the premises of the frozen statement only the working assumption at `Δ = 3` and the
diagonal Theorem 15.80 premise `(n - 3, 2, 3)` are consumed; the Theorem 15.28/15.50/15.60/15.69
premises at `Δ = 3` enter the source only through Theorem 15.80, which the statement already
takes as a premise.
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

/-- **`Prop171StaticConeStepThreeStatement` (hStep) over its four open leaves.** Composes
`prop171StaticConeStepThree_of_children` with the closers of the oriented-rows child
(`orientedNormalizedRowsThree_of_children`) and of the area-bound child
(`coneLinkThreeAreaBound_of_gaussianArea`, whose mass half is proved). -/
theorem prop171StaticConeStepThree_of_leaves
    (hShift : OrientedRegularShiftedRowThreeStatement.{u})
    (hScale : ScaledOrientedRowThreeStatement.{u})
    (hGauss : ConeLinkThreeGaussianAreaStatement.{u})
    (hAsm : Prop171StepThreeAssemblyStatement.{u}) :
    Prop171StaticConeStepThreeStatement.{u} :=
  prop171StaticConeStepThree_of_children (orientedNormalizedRowsThree_of_children hShift hScale)
    (coneLinkThreeAreaBound_of_gaussianArea hGauss) hAsm

end RicciFlow.Bamler.Structure
