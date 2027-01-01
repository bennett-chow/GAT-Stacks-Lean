/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ConeLimitEngineConeGen
import RicciFlow.Bamler.Structure.Prop173ConeLinkChartsProof
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStagedPrime

/-! # The cone-limit producer with the compact-link hypothesis `k + Δ = n`

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Thm_limit_from_almost_cone`
(Theorem 15.80, lines 5742–5777). The link `N` of the cone is compact only in the case
`k = n - Δ` (line 5776; proof lines 5838–5841). For `k < n - Δ` the theorem gives a cone
over a possibly noncompact link. The frozen `SplitConeLimitStatement E k m Δ`
(`ConeLimitEngineCone.lean`) and its general-`n` mirror `SplitConeLimitStatementGen`
conclude a structure with a compact link for every `Δ`, so they are stronger than the source
off the diagonal `k + Δ = n`. Every use site lies on that diagonal:

* `(n, k, m, Δ) = (4, 2, 1, 2)` for the cone-link charts of Proposition 17.3;
* `(n, n - 2, 1, 2)` and `(n, n - 3, 2, 3)` for the staged Proposition 17.1 in dimension `n`.

This file adds the primed statements carrying `k + Δ = n` (add-only; the frozen statements
are unchanged), shows the unprimed ones imply them, and re-closes the use sites over them.
-/

set_option autoImplicit false
open RicciFlow.Analysis.Manifold
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.80 in dimension four, on the compact-link diagonal** (line 5776):
`SplitConeLimitStatement E k m Δ` assumed only when `k + Δ = 4`. -/
def SplitConeLimitStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (k m Δ : ℕ) : Prop :=
  k + Δ = 4 → SplitConeLimitStatement.{u} E k m Δ

/-- **Theorem 15.80 in dimension `n`, on the compact-link diagonal** (line 5776):
`SplitConeLimitStatementGen E n k m Δ` assumed only when `k + Δ = n`. -/
def SplitConeLimitStatementGen' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n k m Δ : ℕ) : Prop :=
  k + Δ = n → SplitConeLimitStatementGen.{u} E n k m Δ

theorem splitConeLimitStatement'_of {k m Δ : ℕ} (h : SplitConeLimitStatement.{u} E k m Δ) :
    SplitConeLimitStatement'.{u} E k m Δ := fun _ => h

theorem splitConeLimitStatementGen'_of {n k m Δ : ℕ}
    (h : SplitConeLimitStatementGen.{u} E n k m Δ) :
    SplitConeLimitStatementGen'.{u} E n k m Δ := fun _ => h

/-- The primed statements agree at `n = 4`. -/
theorem splitConeLimitStatementGen'_four_iff (k m Δ : ℕ) :
    SplitConeLimitStatementGen'.{u} E 4 k m Δ ↔ SplitConeLimitStatement'.{u} E k m Δ :=
  imp_congr_right fun _ => splitConeLimitStatementGen_four_iff k m Δ

/-! ## Re-closed use sites -/

/-- **The cone-link charts over the diagonal cone statement** (`2 + 2 = 4`). -/
theorem twoSplitConeLinkCharts_of_coneLimit'
    (hCone : SplitConeLimitStatement'.{u} E 2 1 2)
    (hW : WorkingAssumptionStatement.{u} E 2)
    (hArc : ArcLengthCircleStatement.{u})
    (hGeom : ConeSectorGeometryStatement.{u} E)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hTests : ConeSectorTestsStatement.{u} E) :
    TwoSplitConeLinkChartsStatement.{u} E :=
  twoSplitConeLinkCharts_of_coneLimit (hCone rfl) hW hArc hGeom hPull hTests

/-- **Level-staged cone-link charts, diagonal form.** As
`TwoSplitConeLinkChartsStagedStatement`, with `SplitConeLimitStatement' E 2 1 (Δ - 1)` in
place of the unprimed cone premise. The use site is `Δ = 3`. -/
def TwoSplitConeLinkChartsStagedStatement' (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Δ : ℕ) : Prop :=
  WorkingAssumptionStatement.{u} E (Δ - 1) →
  CanonicalSplittingRegularity.{u} 4 (Δ - 1) →
  Thm1528NullSliceAEStatement.{u} E 4 (Δ - 1) →
  Thm1550Statement.{u} E 4 (Δ - 1) 2 →
  Thm1560StaticStatement.{u} E 4 (Δ - 1) →
  Thm1569Statement.{u} E 4 (Δ - 1) →
  SplitConeLimitStatement'.{u} E 2 1 (Δ - 1) →
  TwoSplitConeLinkChartsStatement.{u} E

/-- The diagonal staged statement implies the frozen staged statement. -/
theorem twoSplitConeLinkChartsStaged_of_prime {Δ : ℕ}
    (h : TwoSplitConeLinkChartsStagedStatement'.{u} E Δ) :
    TwoSplitConeLinkChartsStagedStatement.{u} E Δ :=
  fun hW hCSR h1528 h1550 h1560 h1569 hCone =>
    h hW hCSR h1528 h1550 h1560 h1569 (splitConeLimitStatement'_of hCone)

/-- **The diagonal staged cone-link charts at `Δ = 3`**, over the same children as
`twoSplitConeLinkChartsStaged_three`. -/
theorem twoSplitConeLinkChartsStaged_three'
    (hArc : ArcLengthCircleStatement.{u})
    (hGeom : ConeSectorGeometryStatement.{u} E)
    (hPull : PullbackMetricTransferStatement.{uE, u})
    (hTests : ConeSectorTestsStatement.{u} E) :
    TwoSplitConeLinkChartsStagedStatement'.{u} E 3 :=
  fun hW _ _ _ _ _ hCone =>
    twoSplitConeLinkCharts_of_coneLimit' hCone hW hArc hGeom hPull hTests

/-- **Level-staged Proposition 17.1 in the other dimensions, diagonal form.** As
`Prop171OtherDimensionsStagedStatement'`, with the two cone premises in the diagonal form
`SplitConeLimitStatementGen'`, at `(n - 2, 1, Δ - 1)` and `(n - 3, 2, Δ)`. At the use site
`Δ = 3` both lie on the diagonal for `n ≥ 3`; at `n = 2` the second is vacuous, and the
source needs no cone there. -/
def Prop171OtherDimensionsStagedStatement'' (Δ : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
    EpsRegCodimTwoDomainStatement.{u} (EuclideanSpace ℝ (Fin n)) →
    WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) (Δ - 1) →
    CanonicalSplittingRegularity.{u} n (Δ - 1) →
    Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n (Δ - 1) →
    Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n (Δ - 1) (n - 2) →
    Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n (Δ - 1) →
    Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n (Δ - 1) →
    Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n Δ →
    Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n Δ (n - 3) →
    Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n Δ →
    Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n Δ →
    SplitConeLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n (n - 2) 1 (Δ - 1) →
    SplitConeLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n (n - 3) 2 Δ →
    Prop171StatementGen.{u} n

/-- The diagonal form implies the primed form (its cone premises are weaker). -/
theorem prop171OtherDimensionsStaged'_of_doublePrime {Δ : ℕ}
    (h : Prop171OtherDimensionsStagedStatement''.{u} Δ) :
    Prop171OtherDimensionsStagedStatement'.{u} Δ :=
  fun n hn h4 a b c d e f g a' b' c' d' hC1 hC2 =>
    h n hn h4 a b c d e f g a' b' c' d' (splitConeLimitStatementGen'_of hC1)
      (splitConeLimitStatementGen'_of hC2)

/-- The unprimed staged statement implies the diagonal form (drop the cone premises). -/
theorem prop171OtherDimensionsStaged_doublePrime_of {Δ : ℕ}
    (h : Prop171OtherDimensionsStagedStatement.{u} Δ) :
    Prop171OtherDimensionsStagedStatement''.{u} Δ :=
  fun n hn h4 a b c d e f g a' b' c' d' _ _ => h n hn h4 a b c d e f g a' b' c' d'

/-- **The frozen `hOther` from the diagonal staged statement at `Δ = 3`**, with the same
guarded per-dimension premises as `prop171OtherDimensions_of_staged'`, the cone premises in
diagonal form. -/
theorem prop171OtherDimensions_of_staged''
    (hStaged : Prop171OtherDimensionsStagedStatement''.{u} 3)
    (hCodim2 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      EpsRegCodimTwoDomainStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 2)
    (hCSR : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → CanonicalSplittingRegularity.{u} n 2)
    (h1528 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n 2)
    (h1550 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n 2 (n - 2))
    (h1560 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n 2)
    (h1569 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n 2)
    (h1528' : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (h1550' : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n 3 (n - 3))
    (h1560' : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (h1569' : ∀ n : ℕ, 2 ≤ n → n ≠ 4 → Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (hCone1 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      SplitConeLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n (n - 2) 1 2)
    (hCone2 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      SplitConeLimitStatementGen'.{u} (EuclideanSpace ℝ (Fin n)) n (n - 3) 2 3) :
    Prop171OtherDimensionsStatement.{u} := fun n hn h4 =>
  hStaged n hn h4 (hCodim2 n hn h4) (hW n hn h4) (hCSR n hn h4) (h1528 n hn h4)
    (h1550 n hn h4) (h1560 n hn h4) (h1569 n hn h4) (h1528' n hn h4) (h1550' n hn h4)
    (h1560' n hn h4) (h1569' n hn h4) (hCone1 n hn h4) (hCone2 n hn h4)

end RicciFlow.Bamler.Structure
