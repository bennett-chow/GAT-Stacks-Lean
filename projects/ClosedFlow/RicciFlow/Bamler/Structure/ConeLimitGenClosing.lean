/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitGenHessianCone

/-! # Theorem 15.80 in dimension `n` at the two use-site instances

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, Theorem `Thm_limit_from_almost_cone`
(Theorem 15.80, lines 5742–5777, proof lines 5779–5856).

**Scope.** Only the two use-site instances are claimed:

* `(k, m, Δ) = (n - 2, 1, 2)` (`splitConeLimitStatementGen'_two`), and
* `(k, m, Δ) = (n - 3, 2, 3)` (`splitConeLimitStatementGen'_three`).

The general `(k, Δ)` form of `SplitConeLimitStatementGen'` is **not** claimed: the frozen
`SplitConeLimitGen` demands a link of sectional curvature one, which follows from the
Einstein condition `Ric_N = (m - 1) g_N` only for link dimension `m ≤ 3`.

The closing theorems are stated by unfolding `SplitConeLimitStatementGen'`
(`k + Δ = n → SplitConeLimitStatementGen E n k m Δ`), since `ConeLimitEngineConePrime`
imports a consumer this layer must not depend on; the check file
`RicciFlow.Checks.ClaudeC.ConeLimitGenPrimeMatch001` confirms the types match.

Each closes, through the proved time normalization (`splitConeLimitTimeShiftGen`), the
proved pair limit, the almost-cone assembly (`splitConeLimitOfPairLimitGen_of_rowChildren`)
and the Hessian ⇒ cone assembly (`hessianConeStructureGen_of_children`, with the proved link
curvature), over the named dimension-`n` children of `ConeLimitGenAlmostCone` and
`ConeLimitGenHessianCone`. At `m = 1` the Einstein child is proved (vacuous). No hypothesis
mentions centred static limits, weak backward pseudolocality, Corollary 17.2, or a uniform
statement.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-! ## `(k, m, Δ) = (n - 2, 1, 2)` -/

/-- **Theorem 15.80 at `(n - 2, 1, 2)` over the almost-cone sub-children.** -/
theorem splitConeLimitStatementGen_two_of_rowChildren {n : ℕ}
    (hmax : RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2)
    (hrad : RadialIdentitiesStatementGen.{u} E n (n - 2))
    (hshell : RowProperShellsStatementGen.{u} E n (n - 2) 2)
    (hcone : HessianConeStructureStatementGen.{u} E n (n - 2) 1) :
    n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 := fun h =>
  splitConeLimitStatementGen_of_children h (by norm_num) (by omega)
    (splitConeLimitOfPairLimitGen_of_rowChildren hmax hrad hshell hcone)

/-- **Theorem 15.80 at `(n - 2, 1, 2)` in one dimension `n`**, over the row-maximal slice,
radial identities, proper shells, and the cone chart, cone measure and link orientation
children. -/
theorem splitConeLimitStatementGen_two_of_children {n : ℕ}
    (hmax : RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2)
    (hrad : RadialIdentitiesStatementGen.{u} E n (n - 2))
    (hshell : RowProperShellsStatementGen.{u} E n (n - 2) 2)
    (hchart : HessianConeChartStatementGen.{u} E n (n - 2) 1)
    (hmeas : ConeMeasureStatementGen.{u} E n (n - 2) 1)
    (hor : ConeLinkOrientationStatementGen.{u} E n (n - 2) 1) :
    n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen_two_of_rowChildren hmax hrad hshell
    (hessianConeStructureGen_of_children hchart coneLinkEinsteinGen_one hmeas hor)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2`** (unfolded), over the named
dimension-`n` children. -/
theorem splitConeLimitStatementGen'_two
    (hmax : ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 2) 2)
    (hrad : ∀ n, RadialIdentitiesStatementGen.{u} E n (n - 2))
    (hshell : ∀ n, RowProperShellsStatementGen.{u} E n (n - 2) 2)
    (hchart : ∀ n, HessianConeChartStatementGen.{u} E n (n - 2) 1)
    (hmeas : ∀ n, ConeMeasureStatementGen.{u} E n (n - 2) 1)
    (hor : ∀ n, ConeLinkOrientationStatementGen.{u} E n (n - 2) 1) :
    ∀ n : ℕ, n - 2 + 2 = n → SplitConeLimitStatementGen.{u} E n (n - 2) 1 2 := fun n =>
  splitConeLimitStatementGen_two_of_children (hmax n) (hrad n) (hshell n) (hchart n)
    (hmeas n) (hor n)

/-! ## `(k, m, Δ) = (n - 3, 2, 3)` -/

/-- **Theorem 15.80 at `(n - 3, 2, 3)` over the almost-cone sub-children.** -/
theorem splitConeLimitStatementGen_three_of_rowChildren {n : ℕ}
    (hmax : RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3)
    (hrad : RadialIdentitiesStatementGen.{u} E n (n - 3))
    (hshell : RowProperShellsStatementGen.{u} E n (n - 3) 3)
    (hcone : HessianConeStructureStatementGen.{u} E n (n - 3) 2) :
    n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 := fun h =>
  splitConeLimitStatementGen_of_children h (by norm_num) (by omega)
    (splitConeLimitOfPairLimitGen_of_rowChildren hmax hrad hshell hcone)

/-- **Theorem 15.80 at `(n - 3, 2, 3)` in one dimension `n`**, over the row-maximal slice,
radial identities, proper shells, and the cone chart, Einstein link, cone measure and link
orientation children. -/
theorem splitConeLimitStatementGen_three_of_children {n : ℕ}
    (hmax : RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3)
    (hrad : RadialIdentitiesStatementGen.{u} E n (n - 3))
    (hshell : RowProperShellsStatementGen.{u} E n (n - 3) 3)
    (hchart : HessianConeChartStatementGen.{u} E n (n - 3) 2)
    (hein : ConeLinkEinsteinStatementGen.{u} E n (n - 3) 2)
    (hmeas : ConeMeasureStatementGen.{u} E n (n - 3) 2)
    (hor : ConeLinkOrientationStatementGen.{u} E n (n - 3) 2) :
    n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 :=
  splitConeLimitStatementGen_three_of_rowChildren hmax hrad hshell
    (hessianConeStructureGen_of_children hchart hein hmeas hor)

/-- **`∀ n, SplitConeLimitStatementGen' E n (n - 3) 2 3`** (unfolded), over the named
dimension-`n` children. -/
theorem splitConeLimitStatementGen'_three
    (hmax : ∀ n, RowMaximalStaticSliceStatementGen.{u} E n (n - 3) 3)
    (hrad : ∀ n, RadialIdentitiesStatementGen.{u} E n (n - 3))
    (hshell : ∀ n, RowProperShellsStatementGen.{u} E n (n - 3) 3)
    (hchart : ∀ n, HessianConeChartStatementGen.{u} E n (n - 3) 2)
    (hein : ∀ n, ConeLinkEinsteinStatementGen.{u} E n (n - 3) 2)
    (hmeas : ∀ n, ConeMeasureStatementGen.{u} E n (n - 3) 2)
    (hor : ∀ n, ConeLinkOrientationStatementGen.{u} E n (n - 3) 2) :
    ∀ n : ℕ, n - 3 + 3 = n → SplitConeLimitStatementGen.{u} E n (n - 3) 2 3 := fun n =>
  splitConeLimitStatementGen_three_of_children (hmax n) (hrad n) (hshell n) (hchart n)
    (hein n) (hmeas n) (hor n)

end RicciFlow.Bamler.Structure
