/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChartUnique
import RicciFlow.Bamler.MetricFlow.ConvergenceChartTimewise

/-!
# Within-limits of two atlas members agree, from `Setting` alone

Lane B2 of Theorem 9.24 (Bamler, *Compactness theory of the space of super Ricci flows*,
Inventiones 2023, `Thm_conv_parab_nbhd`, arXiv v2 `synthflow31-arxiv-2.tex`, Claim 9.24.1, TeX
l.6254–6255), composed with atlas lane A4 (IC-118). Review R-AIR17 of IC-118, advisory A2.

## Main results

- `ConvergenceChart.within_limit_unique_of_setting`: `ConvergenceChart.within_limit_unique` with
  its two `TimewiseTendsto` hypotheses discharged by `ConvergenceChart.timewise_tendsto`. Label C
  given `Setting`, on the statement-level grounds of the atlas form.
-/

open Set Filter MeasureTheory Topology RicciFlow.Geometry
open scoped NNReal ENNReal

noncomputable section

namespace Bamler.MetricFlow

universe u v

namespace SmoothConvergence

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Within-limits of two atlas members agree, from `Setting` alone** (Theorem 9.24, Claim
9.24.1, TeX l.6254–6255, in the atlas form of Theorem 9.21). If `x_n → Kα.lim(p, t)` and
`x_n → Kβ.lim(q, t)` within the correspondence and the two chart intervals overlap in more than a
point, then `Kα.lim(p, t) = Kβ.lim(q, t)`. This is `ConvergenceChart.within_limit_unique` with its
`TimewiseTendsto` hypotheses supplied by A4's `ConvergenceChart.timewise_tendsto`. Label C given
`Setting`, on the statement-level grounds of the atlas form (review R-AIR17, A2). -/
theorem ConvergenceChart.within_limit_unique_of_setting {H : ℝ≥0} (hS : Setting P C J H)
    (Kα Kβ : ConvergenceChart P C J)
    (p : Kα.lim.Carrier) (q : Kβ.lim.Carrier) (t : ℝ) (htα : t ∈ Kα.lim.times)
    (htβ : t ∈ Kβ.lim.times) (hnt : (Kα.lim.times ∩ Kβ.lim.times).Nontrivial)
    (xs : ∀ n, (P (some n)).flow.SpaceTime)
    (hxα : C.PointConvergesWithin (fun o => (extend (Kα.lim.toSpaceTime (p, ⟨t, htα⟩)) xs o).time)
      (fun o => (extend (Kα.lim.toSpaceTime (p, ⟨t, htα⟩)) xs o).point) J)
    (hxβ : C.PointConvergesWithin (fun o => (extend (Kβ.lim.toSpaceTime (q, ⟨t, htβ⟩)) xs o).time)
      (fun o => (extend (Kβ.lim.toSpaceTime (q, ⟨t, htβ⟩)) xs o).point) J) :
    Kα.lim.toSpaceTime (p, ⟨t, htα⟩) = Kβ.lim.toSpaceTime (q, ⟨t, htβ⟩) := by
  with_reducible
    exact Kα.within_limit_unique hS Kβ (Kα.timewise_tendsto hS)
      (Kβ.timewise_tendsto hS) p q t htα htβ hnt xs hxα hxβ

end SmoothConvergence

end Bamler.MetricFlow

end
