/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.Blackbox12Preview
public import GenericTypeI.Defs.Blackbox12Witness

/-!
# Approved Black Box 1: Bamler, *Compactness theory of the space of Super Ricci flows*, Thm. 9.21

Verbatim Lean translation of the author-approved Black Box 1 (`the project notes`, item 1;
the project brief, approved 2026-11-22; Q2 scope decision on 2026-11-22: parts (a) and (f) strictly on
the smooth convergence set `ℛ*` ONLY — `ℛ* = ℛ` is Black Box 2, `BamStructure` Thm. 2.5/2.14).

## Source citation
* R. H. Bamler, *Compactness theory of the space of Super Ricci flows*,
  Invent. Math. 233 (2023), 1121–1277, **Theorem 9.21(a) and (f)** (p. 1254);
* arXiv:2008.09298v2, **Theorem 9.31(a) and (f)**
  (`sources/BamCompact/src-2008.09298v2/synthflow31-arxiv-2.tex`, lines 5430–5455;
  published PDF `sources/BamCompact-Bamler-InventMath-233-2023-published.pdf`,
  p. 1254).

## Non-vacuity and pre-check
* Refuter audit: `x-p1-bb12-refuter-v2` (caught and fixed Findings T1, T2 in `Tangent.lean`).
* Positive-dimensional non-vacuity witnesses (`GenericTypeI/Defs/Blackbox12Witness.lean`,
  `x-p1-bb12-fix-v2`, exit `0`): `Audit.bamCompactSec9_4Hypotheses_euclideanOne`,
  `Audit.smoothConvergenceSet_euclideanOne_eq_univ`,
  `Audit.smoothConvergenceSet_euclideanOne_nonempty`, and
  `Audit.isChartSmoothCloseAt_euclideanOne_id` (genuine `n = 1` static Euclidean Gaussian
  metric flow pair).
* Reviewer sign-off: awaiting reviewer sign-off (`the project notes`).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

universe u

/-- Approved Black Box 1 (verbatim, universe-polymorphic, strictly on `ℛ*` only):
R. H. Bamler, *Compactness theory of the space of Super Ricci flows*,
Invent. Math. 233 (2023), 1121–1277, Theorem 9.21(a),(f) (p. 1254);
arXiv:2008.09298v2, Theorem 9.31(a),(f) (`synthflow31-arxiv-2.tex`, lines 5430–5455).

Under the Section 9.4 hypotheses, the smooth convergence set `ℛ*` is naturally open in
`P_lim.X`, and there exist exhausting diffeomorphisms `ψ_i : U_i → V_i ⊆ ℛ^i` satisfying
`HasExhaustionSmoothConvergence` on `ℛ*` (including smooth convergence of metrics, conjugate
heat kernel densities, and locally bounded conjugate heat flows on `ℛ*_{< t₀}`). -/
axiom bamCompact_thm9_21 : GenericTypeI.BamCompactThm9_21Statement.{u}

end GenericTypeI.Blackbox
