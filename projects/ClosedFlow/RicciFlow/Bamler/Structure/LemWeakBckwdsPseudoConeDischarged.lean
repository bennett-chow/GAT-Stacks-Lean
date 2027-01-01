/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.LemWeakBckwdsPseudoThreaded
import RicciFlow.Bamler.Structure.ConeLimitGenProved

/-! # `Lem_weak_bckwds_pseudo` and `hLim` with the cone engine discharged

Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`, `Lem_weak_bckwds_pseudo` (lines
7165–7181) and `Thm_limit_from_almost_cone` (Theorem 15.80, lines 5742–5777).

The binder `hCone : ∀ n, SplitConeLimitStatementGen' E n (n - 2) 1 2` of
`LemWeakBckwdsPseudoThreaded.lean` is discharged by `splitConeLimitStatementGen'_two_proved`
(`ConeLimitGenProved.lean`). `SplitConeLimitStatementGen' E n k m Δ` is by definition
`k + Δ = n → SplitConeLimitStatementGen E n k m Δ`, so for `n < 2` it holds vacuously
(`0 + 2 ≠ n`), and the proved theorem has exactly this type for every `n`.

The flat-development child `hDev` (Lane B) stays a binder.
-/

set_option autoImplicit false

universe u uE

namespace RicciFlow.Bamler.Structure

variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Theorem 15.80 `Gen′` at `(n - 2, 1, 2)` for every `n`**, including the vacuous cases
`n = 0, 1`. -/
theorem splitConeLimitStatementGen'_two_all :
    ∀ n : ℕ, SplitConeLimitStatementGen'.{u} E n (n - 2) 1 2 :=
  splitConeLimitStatementGen'_two_proved

/-- **`Lem_weak_bckwds_pseudo` at `Δ = 2`, over the flat-development child only.** -/
theorem lemWeakBckwdsPseudoWA_of_dev (hDev : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    LemWeakBckwdsPseudoWAStatement.{u} E :=
  lemWeakBckwdsPseudoWA_of_flatDevelopment splitConeLimitStatementGen'_two_all hDev

/-- **`hLim` over A's three FlatCore leaves and the flat-development child**, with the cone
engine discharged. -/
theorem centredSplitStaticEntropyLimit_of_dev
    (hHarn : CentredChartKernelHarnackStatement.{u} E)
    (hA1 : CentredPastFlatLimitChartsStatement.{u} E)
    (hLapBd : CentredPolePastLaplacianBoundStatement.{u} E)
    (hDev : WeakBckwdsFlatDevelopmentWAStatement.{u} E) :
    CentredSplitStaticEntropyLimitStatement.{u} E :=
  centredSplitStaticEntropyLimit_of_flatDevelopment hHarn hA1 hLapBd
    splitConeLimitStatementGen'_two_all hDev

/-- **`hLim` in dimension four**, over the same four leaves. -/
theorem centredSplitStaticEntropyLimit_four_of_dev
    (hHarn : CentredChartKernelHarnackStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hA1 : CentredPastFlatLimitChartsStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hLapBd : CentredPolePastLaplacianBoundStatement.{0} (EuclideanSpace ℝ (Fin 4)))
    (hDev : WeakBckwdsFlatDevelopmentWAStatement.{0} (EuclideanSpace ℝ (Fin 4))) :
    CentredSplitStaticEntropyLimitStatement.{0} (EuclideanSpace ℝ (Fin 4)) :=
  centredSplitStaticEntropyLimit_of_dev hHarn hA1 hLapBd hDev

end RicciFlow.Bamler.Structure
