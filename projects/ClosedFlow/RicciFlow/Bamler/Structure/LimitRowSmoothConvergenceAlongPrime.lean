/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LimitRowAlongRouteClosed
import RicciFlow.Bamler.Structure.LimitRowSpacetimeGlue

/-!
# 9.31-along with the time-vector clause (`LimitRowSmoothConvergenceAlongStatement'`)

`LimitRowSmoothConvergenceAlongStatement E` is a consumer-tailored fragment of Bamler II,
Theorem 9.31 (synthflow31 l.5430) and omits `ψ_k^* ∂_t → ∂_t`. The add-only sibling
`LimitRowSmoothConvergenceAlongStatement' E` adds Theorem 9.31 along the whole sequence in its
glued-maps form `LimitRowSpacetimeAlongStatement' E`: time-preserving maps `ψ_k` on an
exhaustion of `ℛ*` with `ψ_k^* g_k → g^∞` (slice and joint), **`ψ_k^* ∂_t → ∂_t`**
(`LimitRowSpacetimeMaps.time_vector`), density and curvature-radius floors, `v_k ∘ ψ_k → v^∞`
and two-point kernel convergence. It is still not the full theorem (no heat-kernel clauses
(b), (e), (f) beyond the kernel pairs, and capture (C) forward only).

Both parts are proved with no hypotheses: the fragment is `limitRowSmoothConvergenceAlong`, and
the glued maps are `limitRowSpacetimeAlong'_of_children` over `limitRowSpacetimeGlueAlong` (`hG`)
and `limitRowSpacetimeWholeSequence` (`hW`).
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

variable (E) in
/-- **9.31-along with the time-vector clause**: the fragment `LimitRowSmoothConvergenceAlong` and
the glued maps of Theorem 9.31 along the whole sequence, which include `ψ_k^* ∂_t → ∂_t`
(`LimitRowSpacetimeMaps.time_vector`) jointly in `C^∞` on space-time compacta of `ℛ*`. -/
def LimitRowSmoothConvergenceAlongStatement' : Prop :=
  LimitRowSmoothConvergenceAlongStatement.{u} E ∧ LimitRowSpacetimeAlongStatement'.{u} E

/-- **The glued maps of Theorem 9.31 along the whole sequence** (with `∂_t`), no hypotheses. -/
theorem limitRowSpacetimeAlong' : LimitRowSpacetimeAlongStatement'.{u} E :=
  limitRowSpacetimeAlong'_of_children limitRowSpacetimeGlueAlong limitRowSpacetimeWholeSequence

/-- The glued maps without the kernel pairs, no hypotheses. -/
theorem limitRowSpacetimeAlong : LimitRowSpacetimeAlongStatement.{u} E :=
  limitRowSpacetimeAlong_of_children limitRowSpacetimeGlueAlong limitRowSpacetimeWholeSequence

/-- **9.31-along with the time-vector clause**, no hypotheses. -/
theorem limitRowSmoothConvergenceAlong' : LimitRowSmoothConvergenceAlongStatement'.{u} E :=
  ⟨limitRowSmoothConvergenceAlong, limitRowSpacetimeAlong'⟩

end RicciFlow.Bamler.Structure
