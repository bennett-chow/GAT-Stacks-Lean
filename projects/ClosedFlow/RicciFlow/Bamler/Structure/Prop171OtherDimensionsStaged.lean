/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Cor172Chain
import RicciFlow.Bamler.Structure.Prop173WorkingAssumptionTwo
import RicciFlow.Bamler.Structure.Thm1528DimensionBound
import RicciFlow.Bamler.Structure.Thm1550Full
import RicciFlow.Bamler.Structure.Thm1560Static
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar

/-! # A level-staged sibling of `Prop171OtherDimensionsStatement` (`hOther`)

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`: `Prop_reg_codim_4` (Proposition 17.1,
line 5984) and its reduction proof (lines 6011–6044), with `Prop_eps_reg_codim_4_weaker`
(Proposition 17.3) proved in the paper's order `Δ = 1 → Prop 16.1 → Δ = 2 → Prop 17.3 →
Δ = 3` (lines 6034, 7150).

**Why staged.** The frozen `Prop171OtherDimensionsStatement` closes in commit 6608fd1411
only over `UnitStaticSplitOtherDimensionsStatement`. For `n ≥ 5` that statement is equivalent
to the target given Prop 16.1 (`unitSplitStaticRadiusBound_iff_prop171`), so it carries no
progress. The source route in dimension `n` is instead:

* Prop 17.3 in dimension `n`, from §15 at the level `Δ - 1 = 2`: Theorems 15.28(b, a.e.),
  15.50 with `k = n - 2`, 15.60 (A) and 15.69, inside Theorem 15.80 with `k = n - 2`
  (lines 7303–7316; this mirrors `TwoSplitConeLinkChartsStagedStatement`);
* Prop 16.1 (`EpsRegCodimTwoDomainStatement`) and Prop 17.3 together give the working
  assumption at `Δ = 3` (line 6034; `workingAssumptionThree_of_prop173` at `n = 4`);
* "we may apply `Thm_SS_dimension_bound_limit` and `Thm_limit_from_almost_cone` for
  `Δ = 3`" (lines 6029–6043): in alternative (ii) the limit is `M' × ℝ^{n-3}` with `M'` a
  three-dimensional Ricci-flat, hence flat, cone over an oriented `sec ≡ 1` link of volume
  `< vol S²`, a contradiction. This uses Theorems 15.28, 15.50 (`k = n - 3`), 15.60 (A) and
  15.69 at the level `Δ`.

**Binders.** Each premise is one statement at one level, with no quantifier over levels or
over subsequences. The level-`Δ` §15 premises are §15 theorems: each carries
`CanonicalSplittingRegularity n Δ` as an internal hypothesis, which the proof must
produce from Prop 16.1 and Prop 17.3 at level `Δ - 1`. So no premise assumes the
conclusion, Proposition 17.3, the working assumption at `Δ`, or `hCharts`. The use site is
`Δ = 3`. The statement is a frozen `def` for the refute pass; it is not proved here.
-/

set_option autoImplicit false
universe u
namespace RicciFlow.Bamler.Structure

/-- **Level-staged Proposition 17.1 in the other dimensions** (Bamler III,
`Prop_reg_codim_4`, line 5984, proof lines 6011–6044, via Proposition 17.3, lines
7303–7316). For `n ≥ 2`, `n ≠ 4`, write `Eₙ = ℝⁿ`. Assume Proposition 16.1 on `Eₙ`; the
working assumption and canonical splitting regularity at `Δ - 1`; and Theorems 15.28(b,
a.e.), 15.50 (`k = n - 2`), 15.60 (A) and 15.69 at `Δ - 1` (for Prop 17.3). Assume also
Theorems 15.28(b, a.e.), 15.50 (`k = n - 3`), 15.60 (A) and 15.69 at `Δ`, each conditional
on canonical splitting regularity at `Δ`. Then Proposition 17.1 holds in dimension `n`.
Use site: `Δ = 3`. -/
def Prop171OtherDimensionsStagedStatement (Δ : ℕ) : Prop :=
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
    Prop171StatementGen.{u} n

/-- **The frozen `hOther` from the staged statement at `Δ = 3`**, given the per-dimension
premises at levels `2` and `3`. -/
theorem prop171OtherDimensions_of_staged
    (hStaged : Prop171OtherDimensionsStagedStatement.{u} 3)
    (hCodim2 : ∀ n : ℕ, EpsRegCodimTwoDomainStatement.{u} (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ n : ℕ, WorkingAssumptionStatement.{u} (EuclideanSpace ℝ (Fin n)) 2)
    (hCSR : ∀ n : ℕ, CanonicalSplittingRegularity.{u} n 2)
    (h1528 : ∀ n : ℕ, Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n 2)
    (h1550 : ∀ n : ℕ, Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n 2 (n - 2))
    (h1560 : ∀ n : ℕ, Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n 2)
    (h1569 : ∀ n : ℕ, Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n 2)
    (h1528' : ∀ n : ℕ, Thm1528NullSliceAEStatement.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (h1550' : ∀ n : ℕ, Thm1550Statement.{u} (EuclideanSpace ℝ (Fin n)) n 3 (n - 3))
    (h1560' : ∀ n : ℕ, Thm1560StaticStatement.{u} (EuclideanSpace ℝ (Fin n)) n 3)
    (h1569' : ∀ n : ℕ, Thm1569Statement.{u} (EuclideanSpace ℝ (Fin n)) n 3) :
    Prop171OtherDimensionsStatement.{u} := fun n hn h4 =>
  hStaged n hn h4 (hCodim2 n) (hW n) (hCSR n) (h1528 n) (h1550 n) (h1560 n) (h1569 n)
    (h1528' n) (h1550' n) (h1560' n) (h1569' n)

end RicciFlow.Bamler.Structure
