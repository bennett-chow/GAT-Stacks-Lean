/-
Copyright (c) 2026 GenericTypeI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import GenericTypeI.Defs.Blackbox12Preview
public import GenericTypeI.Defs.Blackbox12Witness

/-!
# Approved Black Box 2: Bamler, *Structure theory of non-collapsed limits of Ricci flows*

Verbatim Lean translation of the author-approved Black Box 2 (`the project notes`, item 2;
the project brief, approved 2026-11-22): Theorems 2.5, 2.10, 2.14, 2.16(d), 2.18, 2.37, and 2.43 of
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2.

## Source citation
* R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2
  (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`):
  - Theorem 2.5 (codimension-4 regularity & `ℛ* = ℛ` on `(-T_i, 0]`, lines 509–524);
  - Theorem 2.10 (pointwise curvature / Nash-entropy `ε`-regularity, lines 560–575);
  - Theorem 2.14 (general non-collapsed limits on open negative intervals, lines 655–680);
  - Theorem 2.16(d) (static cone / singular-space structure, lines 700–745);
  - Theorem 2.18 (metric soliton structure of limits with constant Nash entropy, lines 760–795);
  - Theorem 2.37 (terminal Nash entropy, metric soliton tangent flows, and smooth extension for
    terminal kernels on closed 3-dimensional Ricci flows, lines 990–1030);
  - Theorem 2.43 (3D tangent-flow classification / nonnegative sectional curvature,
    lines 1090–1115).

## Non-vacuity and pre-check
* Refuter audit: `x-p1-bb12-refuter-v2` (caught and fixed Findings B1, B2, B3a, B3b in
  `Blackbox12Preview.lean`).
* Non-vacuity witnesses (`GenericTypeI/Defs/Blackbox12Witness.lean`, `x-p1-bb12-fix-v2`,
  exit `0`): `Audit.noncollapsedMetricFlowPair_euclideanOneZero`,
  `Audit.isLeftOpenInterval_parabolicRescale_Ioo`,
  `Audit.isGeneralNoncollapsedSmoothFLimit_pointIioZero`, and
  `Audit.isNoncollapsedSmoothFLimit_pointIicZero`.
* Reviewer sign-off: awaiting reviewer sign-off (`the project notes`).
-/

@[expose] public section

set_option autoImplicit false

namespace GenericTypeI.Blackbox

universe u uE uH

/-- Approved Black Box 2, Theorem 2.5 (verbatim, universe-polymorphic):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.5 (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 509–524). -/
axiom bamStructure_thm2_5 : GenericTypeI.BamStructureThm2_5Statement.{u}

/-- Approved Black Box 2, Theorem 2.10 (verbatim, universe-polymorphic):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.10 (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 560–575). -/
axiom bamStructure_thm2_10 : GenericTypeI.BamStructureThm2_10Statement.{u}

/-- Approved Black Box 2, Theorem 2.14 (verbatim, universe-polymorphic):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.14 (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 655–680). -/
axiom bamStructure_thm2_14 : GenericTypeI.BamStructureThm2_14Statement.{u}

/-- Approved Black Box 2, Theorem 2.16(d) (verbatim, universe-polymorphic):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.16(d) (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 700–745). -/
axiom bamStructure_thm2_16d : GenericTypeI.BamStructureThm2_16dStatement.{u}

/-- Approved Black Box 2, Theorem 2.18 (verbatim, universe-polymorphic):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.18 (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 760–795). -/
axiom bamStructure_thm2_18 : GenericTypeI.BamStructureThm2_18Statement.{u}

/-- Approved Black Box 2, Theorem 2.37 (verbatim, universe-polymorphic, `n = 3`):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.37 (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 990–1030). -/
axiom bamStructure_thm2_37
    {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type uH} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H}
    {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I (⊤ : ℕ∞) M] [IsManifold I 1 M]
    [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M] :
    GenericTypeI.BamStructureThm2_37Statement (E := E) (H := H) (I := I) (M := M)

/-- Approved Black Box 2, Theorem 2.43 (verbatim, universe-polymorphic, `n ≤ 3`):
R. H. Bamler, *Structure theory of non-collapsed limits of Ricci flows*, arXiv:2009.03243v2,
Theorem 2.43 (`sources/BamStructure/src-2009.03243v2/RF-30-arxiv-2.tex`, lines 1090–1115). -/
axiom bamStructure_thm2_43 : GenericTypeI.BamStructureThm2_43Statement.{u}

end GenericTypeI.Blackbox
