/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop171OtherDimensionsStaged
import RicciFlow.Bamler.Structure.ConeLimitEngineConeGen

/-! # The staged `hOther` with the dimension-`n` cone engine as premises

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_reg_codim_4` (Proposition 17.1,
line 5984, reduction proof lines 6011–6044) via `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3, lines 6003–6009, proof lines 7150–7316).

**Why a primed sibling.** A refute pass on `Prop171OtherDimensionsStagedStatement` returned
CONDITIONAL: its proof needs `Thm_limit_from_almost_cone` (Theorem 15.80, lines
5742–5777) in dimension `n`, twice, and the repository's `SplitConeLimitStatement` is
four-dimensional. The primed statement adds the two dimension-`n` instances
`SplitConeLimitStatementGen`:

* `k = n - 2`, link dimension `1`, level `Δ - 1`: inside Prop 17.3 in dimension `n`
  (lines 7303–7316);
* `k = n - 3`, link dimension `2`, level `Δ`: alternative (ii) of the Prop 17.1
  contradiction at `Δ = 3` (lines 6034–6043).

**Binders.** Each premise is one statement at one level `Δ - 1` or `Δ` and one dimension
`n`; no hypothesis quantifies over all levels `Δ` or over all subsequences `φ` at the top
level. (The §15 premises do quantify over subsequences inside their conclusions, as the
source theorems do.) The level-`Δ` §15 premises carry `CanonicalSplittingRegularity n Δ`
as an internal hypothesis, so no premise assumes Proposition 17.3, the working assumption
at `Δ`, or the conclusion. `prop171OtherDimensionsStaged_of_prime` shows the primed
statement is no stronger than the unprimed one. Use site: `Δ = 3`.
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

/-- **Level-staged Proposition 17.1 in the other dimensions, with the dimension-`n` cone
engine** (Bamler III, `RF-30-arxiv-2.tex`, `Prop_reg_codim_4`, line 5984, proof lines
6011–6044, via Proposition 17.3, lines 7303–7316, and `Thm_limit_from_almost_cone`,
lines 5742–5777). The premises of `Prop171OtherDimensionsStagedStatement Δ`, together
with Theorem 15.80 on `ℝⁿ` for `(k, m) = (n - 2, 1)` at level `Δ - 1` and for
`(k, m) = (n - 3, 2)` at level `Δ`. Use site: `Δ = 3`. -/
def Prop171OtherDimensionsStagedStatement' (Δ : ℕ) : Prop :=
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
    SplitConeLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n (n - 2) 1 (Δ - 1) →
    SplitConeLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n (n - 3) 2 Δ →
    Prop171StatementGen.{u} n

/-- **The frozen `hOther` from the primed staged statement at `Δ = 3`**, given the
per-dimension premises at levels `2` and `3` for `2 ≤ n`, `n ≠ 4`. -/
theorem prop171OtherDimensions_of_staged'
    (hStaged : Prop171OtherDimensionsStagedStatement'.{u} 3)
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
      SplitConeLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n (n - 2) 1 2)
    (hCone2 : ∀ n : ℕ, 2 ≤ n → n ≠ 4 →
      SplitConeLimitStatementGen.{u} (EuclideanSpace ℝ (Fin n)) n (n - 3) 2 3) :
    Prop171OtherDimensionsStatement.{u} := fun n hn h4 =>
  hStaged n hn h4 (hCodim2 n hn h4) (hW n hn h4) (hCSR n hn h4) (h1528 n hn h4)
    (h1550 n hn h4) (h1560 n hn h4) (h1569 n hn h4) (h1528' n hn h4) (h1550' n hn h4)
    (h1560' n hn h4) (h1569' n hn h4) (hCone1 n hn h4) (hCone2 n hn h4)

/-- **The primed statement is no stronger.** The unprimed staged statement implies the
primed one, by dropping the two cone-engine premises. -/
theorem prop171OtherDimensionsStaged_of_prime (Δ : ℕ)
    (h : Prop171OtherDimensionsStagedStatement.{u} Δ) :
    Prop171OtherDimensionsStagedStatement'.{u} Δ :=
  fun n hn h4 hCodim2 hW hCSR h1528 h1550 h1560 h1569 h1528' h1550' h1560' h1569' _ _ =>
    h n hn h4 hCodim2 hW hCSR h1528 h1550 h1560 h1569 h1528' h1550' h1560' h1569'

end RicciFlow.Bamler.Structure
