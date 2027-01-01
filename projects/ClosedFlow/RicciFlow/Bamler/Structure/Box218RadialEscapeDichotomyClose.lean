/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Analysis.Manifold.IntegralCurveEscapeOnOpen
import RicciFlow.Bamler.Structure.Box218RadialEscapeDichotomyProof

/-! # Box 2.18, (Db-2a) closed: a starting point that is not good escapes to `𝒮_X`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem 2.18, behind l.770.

The only child of `box218RadialEscapeDichotomy_of_children`, the generic escape lemma
`IntegralCurveEscapeOnOpenStatement`, is the case `I = 𝓡 n` of
`RicciFlow.Analysis.Manifold.exists_isMIntegralCurveOn_Ico_escape` (forward maximal integral curve
of a field `C¹` on an open set, built by gluing witnesses up to the supremum of existence times).
Hence (Db-2a) `Box218RadialEscapeDichotomyStatement` holds.
-/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Structure

/-- **The generic escape lemma** for a vector field `C¹` on an open set of a smooth Hausdorff
`n`-manifold. -/
theorem integralCurveEscapeOnOpen : IntegralCurveEscapeOnOpenStatement := by
  intro n M _ _ _ _ v U hU hv x₀ T hx₀ hT
  exact RicciFlow.Analysis.Manifold.exists_isMIntegralCurveOn_Ico_escape hU hv hx₀ hT

/-- **(Db-2a).** A starting point that is not good escapes: its forward integral curve of
`V = -∇r` reaches `𝒮_X` before time `r(a')`. -/
theorem box218RadialEscapeDichotomy : Box218RadialEscapeDichotomyStatement :=
  box218RadialEscapeDichotomy_of_children integralCurveEscapeOnOpen

end RicciFlow.Bamler.Structure
