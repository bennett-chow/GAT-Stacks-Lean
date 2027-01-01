/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Box27RowRescaleIdent
import RicciFlow.Bamler.Structure.Box27RowClose
import RicciFlow.Bamler.Structure.Box27DiagonalAssembly
import RicciFlow.Bamler.Structure.Box27Tangent
import RicciFlow.Bamler.Structure.Box211DiagonalAssembly
import RicciFlow.Bamler.Structure.Box211DiagonalLimit

/-! # Boxes #2 and #4: the proved diagonal row-closeness assembled

The rescaled-row identification (`box27RowRescaleIdent`) closes the diagonal row-closeness
(`box27DiagonalRowClose`), the analytic child shared by Addendum 2.7 (box #2) and Theorem 2.11
(box #4). With Theorem 15.45 (a) in the setting of Subsection 2.3 (`box210IntrinsicConvergence`),
both boxes are restated over the children that remain.
-/

set_option autoImplicit false

namespace RicciFlow.Bamler.Structure

/-- The diagonal row-closeness, unconditionally. -/
theorem box27DiagonalRowClose : Box27DiagonalRowCloseStatement :=
  box27DiagonalRowClose_of_children box27RowRescaleIdent

/-- The tangent diagonal rows of box #2, over the null condition. -/
theorem box27TangentDiagonalRows_of_null (hnull : Box210NullEveryStatement) :
    Box27TangentDiagonalRowsStatement :=
  box27TangentDiagonalRows_of_close box27DiagonalRowClose box210IntrinsicConvergence hnull

/-- **Bamler III, Addendum 2.7**, over the final intrinsic convergence, the row Nash
convergence, the tangent compactness and the null condition. -/
theorem bamStruct_add_2_7_of_remaining (hfin : Box27FinalIntrinsicStatement)
    (hrow : Box27RowNashStatement) (hcpt : Box27TangentCompactnessStatement)
    (hnull : Box210NullEveryStatement) : BamStructBoxes.bamStruct_add_2_7_Statement :=
  bamStruct_add_2_7_of_children hfin hrow
    (box27TangentLimit_of_children (box27TangentDiagonalRows_of_null hnull) hcpt) hnull

/-- The tangent diagonal Nash convergence of box #4, over the null condition and the
diagonal-limit Nash child. -/
theorem box211TangentDiagonalNash_of_null (hnull : Box210NullEveryStatement)
    (hdl : Box211DiagonalLimitNashStatement) : Box211TangentDiagonalNashStatement :=
  box211TangentDiagonalNash_of_children box27DiagonalRowClose box210IntrinsicConvergence hnull hdl

/-- **Bamler III, Theorem 2.11**, over the null condition, the Nash transfer, the row Nash
convergence of box #2 and the based-Nash identity. -/
theorem bamStruct_thm_2_11_of_remaining (hnull : Box210NullEveryStatement)
    (htr : ∀ n [NeZero n], RFLimitNashTransferStatement n) (hrow : Box27RowNashStatement)
    (hid : Box211LimitNashBasedStatement) : BamStructBoxes.bamStruct_thm_2_11_Statement :=
  bamStruct_thm_2_11_of_diagonal_children hnull htr box27DiagonalRowClose
    (box211DiagonalLimitNash_of_children hrow hnull hid)

end RicciFlow.Bamler.Structure
