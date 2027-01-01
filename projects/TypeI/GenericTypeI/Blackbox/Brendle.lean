/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.Blackbox4Upgrade

/-!
# Approved Black Box 4: Brendle, *Ancient solutions to the Ricci flow in dimension 3*, Theorem 1.3

Verbatim Lean translation of the author-approved Black Box 4 (`the project notes`, item 4;
the project brief, approved 2026-11-22).

## Source citation
* S. Brendle, *Ancient solutions to the Ricci flow in dimension 3*,
  Acta Math. 225 (2020), 1–102, **Theorem 1.3** (p. 2);
* arXiv:1811.02559v3, `main.thm.c` (`sources/B/src-1811.02559v3/main.tex`, lines 27–50;
  published PDF `sources/B/brendle-acta-2020-published.pdf`, p. 2).

## Non-vacuity and pre-check
* Non-vacuity witnesses: `GenericTypeI.brendle_cylinder_nonvacuity_at` and
  `GenericTypeI.brendle_cylinder_instantiates_at` (`GenericTypeI/Defs/Blackbox4Upgrade.lean`),
  plus `GenericTypeI.BrendleCylinder.brendle_nonvacuity_cylinder`
  (`GenericTypeI/Defs/Blackbox4Preview.lean`), proving that the standard shrinking cylinder
  `S² × ℝ` satisfies all hypotheses and the cylinder alternative.
* Model/universe upgrade: `GenericTypeI/Defs/Blackbox4Upgrade.lean` (`x-p1-bb4-upgrade-v2`)
  generalizes `BrendleThm13Statement` from `PointedFlowData.{0,0,0} (I := CylI)` to
  `BrendleThm13StatementAt.{u}` in `ThreeModel` at arbitrary universe `u` and proves
  equivalence with the `CylI` formulation (`brendleThm13StatementAt_iff_cyl`,
  `brendleThm13StatementAt_zero_iff`).
* Worker refuter audit: `GenericTypeI/Defs/Blackbox45Audit.lean` (`x-p1-bb45-refuter`).
* Reviewer sign-off: awaiting reviewer sign-off (`the project notes`).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

universe u

/-- Approved Black Box 4 (verbatim, universe-polymorphic, `ThreeModel`):
S. Brendle, *Ancient solutions to the Ricci flow in dimension 3*,
Acta Math. 225 (2020), 1–102, Theorem 1.3 (p. 2); arXiv:1811.02559v3, `main.thm.c`.

Every noncompact three-dimensional ancient κ-solution is isometric as a Ricci flow to either a
family of shrinking round cylinders `S² × ℝ` (or a quotient thereof, expressed via a smooth
surjective Riemannian covering map from the standard shrinking cylinder) or to the Bryant steady
gradient Ricci soliton. -/
axiom brendle_thm13 : GenericTypeI.BrendleThm13StatementAt.{u}

end GenericTypeI.Blackbox
