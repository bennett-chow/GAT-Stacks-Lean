/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.NashEntropyConv
import RicciFlow.Bamler.Structure.NashFloorRow
import RicciFlow.Bamler.Structure.LimitRowWindowNash
import RicciFlow.Bamler.Structure.LimitRowWindowRowChart
import RicciFlow.Bamler.Structure.LimitRowRegularStarAssembly

/-! # Theorem 15.45(a)′ and (b)′ unconditionally; `ℛ ⊆ ℛ*` on limit rows over (c)′

`nashTransferEntropyConvergence'` (Bamler III `Thm_NN_in_limit` (a), primed) is proved, so
Theorem 15.45(b)′ holds (`thm1545b'`), the window Nash-entropy convergence holds, and the window
Nash transfer and `LimitRowRegularStarStatement` rest only on the small-scale statement (c)′.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Theorem 15.45(b)′**, unconditionally. -/
theorem thm1545b' [NeZero (Module.finrank ℝ E)] : Thm1545bStatement'.{u} E :=
  thm1545b'_of_entropyConvergence (nashTransferEntropyConvergence'.{u} E)

variable (E) in
/-- **Window Nash-entropy convergence** (`Thm_NN_in_limit` (a) on limit-row windows). -/
theorem limitRowWindowEntropyConvergence : LimitRowWindowEntropyConvergenceStatement.{u} E :=
  limitRowWindowEntropyConvergence_of_prime fun [NeZero _] => nashTransferEntropyConvergence'.{u} E

variable (E) in
/-- **Window Nash transfer**, over the small-scale statement (c)′. -/
theorem limitRowWindowNashTransfer_of_smallScale
    (hc : ∀ [NeZero (Module.finrank ℝ E)], NashTransferSmallScaleStatement'.{u} E) :
    LimitRowWindowNashTransferStatement.{u} E :=
  limitRowWindowNashTransfer_of_children (limitRowWindowEntropyConvergence E)
    (limitRowWindowSmallScale_of_prime hc)

variable (E) in
/-- **`ℛ ⊆ ℛ*` on limit rows**, over the small-scale statement (c)′. -/
theorem limitRowRegularStar_of_smallScale
    (hc : ∀ [NeZero (Module.finrank ℝ E)], NashTransferSmallScaleStatement'.{u} E) :
    LimitRowRegularStarStatement.{u} E :=
  limitRowRegularStar_of_children (limitRowWindowNashTransfer_of_smallScale E hc)
    limitRowWindowRowChart

end RicciFlow.Bamler.Structure
