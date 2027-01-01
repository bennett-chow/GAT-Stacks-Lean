/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.CodimTwoFlatLimitScalarFourProof
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed

/-!
# The flat-limit scalar step (`hFlatG`), closed in dimension `n ≥ 2`

`CodimTwoFlatLimitScalarStatementGen E n` (Prop 16.1, Claim `Cl_eps_static`, limit step) is
`codimTwoFlatLimitScalarGen_of_along_star` over Theorem 9.31-along
(`limitRowSmoothConvergenceAlong`) and `ℛ ⊆ ℛ*` (`limitRowRegularStar`), both proved with no
hypotheses. The only remaining binder is the dimension bound `2 ≤ n`.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **The flat-limit scalar step** (`hFlatG`) in every dimension `n ≥ 2`. -/
theorem codimTwoFlatLimitScalarGen {n : ℕ} (hn : 2 ≤ n) :
    CodimTwoFlatLimitScalarStatementGen.{u} E n :=
  codimTwoFlatLimitScalarGen_of_along_star hn limitRowSmoothConvergenceAlong
    (limitRowRegularStar E)

end RicciFlow.Bamler.Structure
