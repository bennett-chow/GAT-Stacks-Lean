/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed

/-!
# The slice child of the limit-row slice engine, proved

Bamler II (Inventiones 2023), Theorem 9.21 (arXiv v2 numbering 9.31, `Thm_smooth_convergence`)
at one slice. The frozen child `LimitRowSmoothSetSliceStatement E`
(`RegularPartSliceEngine.lean`, child 3 of `limitRowSliceEngine_of_children`) follows from
clause (A) of the consumer-tailored fragment `LimitRowSmoothConvergenceAlongStatement E` via the
adapter `limitRowSmoothSetSlice_of_along` (`RegularPartAlong.lean`), and that fragment is proved
with no hypotheses (`limitRowSmoothConvergenceAlong`, `LimitRowAlongRouteClosed.lean`).

No cycle: the fragment's proof does not use the slice engine; `RegularPartAlong.lean` imports
`RegularPartSliceEngine.lean` only for the statement of the child.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Child 3 of the slice engine (Theorem 9.21 = arXiv 9.31 at one slice)**, no hypotheses:
a nonempty regular chart of the limit whose slice at a window time lies in `ℛ*` has dimension
`dim E` and carries a `SliceConvergence` of the rows along `φ`. -/
theorem limitRowSmoothSetSlice : LimitRowSmoothSetSliceStatement.{u} E :=
  limitRowSmoothSetSlice_of_along limitRowSmoothConvergenceAlong

end RicciFlow.Bamler.Structure
