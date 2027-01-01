/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.Blackbox45Audit

/-!
# Approved Black Box 5: Bamler, *Long-time behavior of 3-dimensional Ricci flow*, Corollary 1.2

Verbatim Lean translation of the author-approved Black Box 5 (`the project notes`, item 5;
the project brief, approved 2026-11-22; used only for the meagre ⇔ nowhere dense equivalence in
Section 3).

## Source citation
* R. H. Bamler, *Long-time behavior of 3-dimensional Ricci flow: Introduction*,
  Geom. Topol. 22 (2018), 757–774, **Corollary 1.2** (p. 760), with standing assumption
  "closed and orientable" (p. 758);
* arXiv:1411.6658v2, `Cor:nonsingflow`
  (`sources/BamLong/src-1411.6658v2/0-Introduction-update-3.tex`, lines 189 and 229–233;
  published PDF `sources/BamLong/gt-v22-n2-p03-published.pdf`, pp. 758, 760).

## Non-vacuity and pre-check
* Non-vacuity witness: `GenericTypeI.BamLongFlatTorus.bamlong_nonvacuity_flatTorus`
  (`GenericTypeI/Defs/Blackbox5Preview.lean:224`), proving that the stationary flat 3-torus
  satisfies all hypotheses and the conclusion (`C = 1`).
* Worker refuter audit: `GenericTypeI/Defs/Blackbox45Audit.lean` (`x-p1-bb45-refuter`, verified
  empty, disconnected, nonorientable, maximalTime, and curvature-norm edge cases, and generalized
  from `Type 0` to `universe u` via `Audit.BamLongCor12StatementAt.{u}`).
* Reviewer sign-off: awaiting reviewer sign-off (`the project notes`).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

universe u

/-- Approved Black Box 5 (verbatim, universe-polymorphic):
R. H. Bamler, *Long-time behavior of 3-dimensional Ricci flow: Introduction*,
Geom. Topol. 22 (2018), 757–774, Corollary 1.2 (p. 760; standing assumption closed and orientable,
p. 758); arXiv:1411.6658v2, `Cor:nonsingflow` (`0-Introduction-update-3.tex`, lines 189, 229–233).

For any closed, orientable smooth 3-manifold `M` and initial metric `g₀` whose maximal Ricci flow
is immortal (`maximalTime g₀ = ⊤`), there exists `C < ∞` such that `|Rm_t| < C / (t + 1)` for all
`t ≥ 0`. -/
axiom bamLong_cor12 : GenericTypeI.Audit.BamLongCor12StatementAt.{u}

end GenericTypeI.Blackbox
