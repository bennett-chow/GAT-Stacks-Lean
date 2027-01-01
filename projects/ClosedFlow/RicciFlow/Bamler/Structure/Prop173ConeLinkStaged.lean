/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.Prop173FrontierChart
import RicciFlow.Bamler.Structure.ConeLimitEngineCone
import RicciFlow.Bamler.Structure.Thm1528DimensionBound
import RicciFlow.Bamler.Structure.Thm1550Full
import RicciFlow.Bamler.Structure.Thm1560Static
import RicciFlow.Bamler.Structure.Thm1569SelfSimilar

/-! # A level-staged sibling of the cone-link charts child

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, proof of
`Prop_eps_reg_codim_4_weaker` (Proposition 17.3), "Proof of the main proposition",
lines ~7303–7316. The frozen child `TwoSplitConeLinkChartsStatement E` (`hCharts`,
`Prop173ConeLink.lean`) records that step. Its source uses:

* `𝔽`-compactness of the rows (Bamler II; not level dependent);
* `Thm_SS_dimension_bound_limit` (Theorem 15.28, line 4988), part (b) in the
  almost-every-time form `dν_{x∞;t}(𝒮_t) = 0` for a.e. `t < 0` (line 7307), which is the
  form printed for `Δ = 1, 2`: Lean `Thm1528NullSliceAEStatement E n Δ`;
* `Thm_limit_from_almost_cone` (Theorem 15.80, line 5742) with `k = n - 2 = n - Δ`, so
  that the link is compact and `ℛ ≅ (M'∞ × ℝ^{n-2}) × ℝ₋` (line 7312): Lean
  `SplitConeLimitStatement E 2 1 Δ` (`k = 2`, link dimension `m = 1`);
* inside the proof of Theorem 15.80 (line 5774): `Thm_limit_from_strong_splitting`
  (Theorem 15.50), `Thm_limit_from_static` (Theorem 15.60, case (A), since the rows are
  `(εᵢ, 1)`-static) and `Thm_limit_from_selfsimilar` (Theorem 15.69): Lean
  `Thm1550Statement E n Δ 2`, `Thm1560StaticStatement E n Δ`, `Thm1569Statement E n Δ`.

**Which level.** When Proposition 17.3 is proved, `Aspt_working_ass` is known only for
`Δ = 1, 2` (line 7150, and line 6034: Prop 16.1 together with Prop 17.3 is what yields
`Δ = 3`). The case `k = n - Δ` of Theorem 15.80 is exactly what lets the paper work at
`Δ = 2` with `k = n - 2`. So `hCharts` serves level `3` and its §15 inputs are at level
`2 = 3 - 1`. The project proves the levels in the order `Δ = 1 → Prop 16.1 → Δ = 2 →
Prop 17.3 → Δ = 3 → Cor 17.2 / Δ = 4`; a route to `hCharts` through §15 at an unrestricted
level would be circular.

**The staged statement.** `TwoSplitConeLinkChartsStagedStatement E Δ` is indexed by the level
`Δ` that the cone-link step serves. Every premise is a single statement at the single level
`Δ - 1`: the working assumption in both of its project forms (closed unit,
`WorkingAssumptionStatement E (Δ - 1)`, consumed by `SplitConeLimitStatement`; canonical
frame, `CanonicalSplittingRegularity 4 (Δ - 1)`, consumed by the Theorem 15.xx statements)
and the five §15 statements listed above. No premise is quantified over levels. The
conclusion is verbatim `TwoSplitConeLinkChartsStatement E`. The use site is `Δ = 3`
(`twoSplitConeLinkCharts_of_staged`). The statement is a frozen `def` for the refute pass;
it is not proved here.
-/

set_option autoImplicit false
universe u uE
namespace RicciFlow.Bamler.Structure
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Level-staged cone-link charts** (Bamler III, proof of `Prop_eps_reg_codim_4_weaker`,
`RF-30-arxiv-2.tex` ~7303–7316). For the level `Δ` served by the cone-link step: given the
working assumption and Theorems 15.28(b, a.e.), 15.50 (`k = 2`), 15.60 (A), 15.69 and 15.80
(`k = 2`, `m = 1`), each only at the level `Δ - 1` in dimension `4`, the frozen
`TwoSplitConeLinkChartsStatement E` holds. The use site is `Δ = 3`. -/
def TwoSplitConeLinkChartsStagedStatement (E : Type uE) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (Δ : ℕ) : Prop :=
  WorkingAssumptionStatement.{u} E (Δ - 1) →
  CanonicalSplittingRegularity.{u} 4 (Δ - 1) →
  Thm1528NullSliceAEStatement.{u} E 4 (Δ - 1) →
  Thm1550Statement.{u} E 4 (Δ - 1) 2 →
  Thm1560StaticStatement.{u} E 4 (Δ - 1) →
  Thm1569Statement.{u} E 4 (Δ - 1) →
  SplitConeLimitStatement.{u} E 2 1 (Δ - 1) →
  TwoSplitConeLinkChartsStatement.{u} E

/-- **The frozen `hCharts` from the staged statement at its use level `Δ = 3`**, once the
level-`2` premises are supplied. -/
theorem twoSplitConeLinkCharts_of_staged
    (hStaged : TwoSplitConeLinkChartsStagedStatement.{u} E 3)
    (hW : WorkingAssumptionStatement.{u} E 2)
    (hCSR : CanonicalSplittingRegularity.{u} 4 2)
    (h1528 : Thm1528NullSliceAEStatement.{u} E 4 2)
    (h1550 : Thm1550Statement.{u} E 4 2 2)
    (h1560 : Thm1560StaticStatement.{u} E 4 2)
    (h1569 : Thm1569Statement.{u} E 4 2)
    (hCone : SplitConeLimitStatement.{u} E 2 1 2) :
    TwoSplitConeLinkChartsStatement.{u} E :=
  hStaged hW hCSR h1528 h1550 h1560 h1569 hCone

/-- **Proposition 17.3, frontier, with `hCharts` replaced by its staged sibling.** The
closed-unit working assumption at `Δ = 2` is supplied by the generic §16 children
(`workingAssumptionTwo_frontierGen`); the remaining level-`2` premises are explicit. -/
theorem prop173_frontier_codimTwoGen_chart_staged (hdim : Module.finrank ℝ E = 4)
    (hFlatG : CodimTwoFlatLimitScalarStatementGen.{u} E 4)
    (hConeLimG : CodimTwoConeSliceLimitStatementGen.{u} E 4)
    (hDegG : CodimTwoHalfSpaceDegreeStatementGen.{u} E 4)
    (hLim : CentredSplitStaticEntropyLimitStatement.{u} E)
    (hStaged : TwoSplitConeLinkChartsStagedStatement.{u} E 3)
    (hCSR : CanonicalSplittingRegularity.{u} 4 2)
    (h1528 : Thm1528NullSliceAEStatement.{u} E 4 2)
    (h1550 : Thm1550Statement.{u} E 4 2 2)
    (h1560 : Thm1560StaticStatement.{u} E 4 2)
    (h1569 : Thm1569Statement.{u} E 4 2)
    (hCone : SplitConeLimitStatement.{u} E 2 1 2) :
    Prop173Statement.{u} E :=
  prop173_frontier_codimTwoGen_chart hdim hFlatG hConeLimG hDegG hLim
    (twoSplitConeLinkCharts_of_staged hStaged
      (workingAssumptionTwo_frontierGen hdim hFlatG hConeLimG hDegG) hCSR h1528 h1550 h1560
      h1569 hCone)

end RicciFlow.Bamler.Structure
