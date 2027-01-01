/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesUniformProof
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesIntegrableProof
import RicciFlow.Bamler.Structure.Thm1550EntropyLocalLinesBallProof

/-! # Theorem 15.50 (v): uniform local lines at equal entropy (M2), closed

`thm1550EntropyLocalLines`: the frozen `Thm1550EntropyLocalLinesStatement`
(`Thm1550CompletenessTwoChildren.lean`), from `thm1550EntropyLocalLines_of_open`
(`Thm1550EntropyLocalLinesScale.lean`) with its three open children proved:
`thm1550NashIntegrable`, `thm1550EntropyBall` and `thm1550LocalUniformLines`.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **Theorem 15.50 (v), M2 (`Thm1550EntropyLocalLinesStatement`)**, with no open children. -/
theorem thm1550EntropyLocalLines {k : ℕ} : Thm1550EntropyLocalLinesStatement.{u} E k :=
  thm1550EntropyLocalLines_of_open E (thm1550NashIntegrable E) (thm1550EntropyBall E)
    (thm1550LocalUniformLines E)

end RicciFlow.Bamler.Structure
