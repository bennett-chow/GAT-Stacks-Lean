/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TimeContinuity
/-!
# One-sided time continuity survives arbitrary time restriction

Future (respectively past) continuity at a time is time continuity of the restriction to
the closed future (respectively past) of that time. Restricting the flow to ANY time subset
containing the reference time preserves it, exactly as for two-sided time continuity
(`Bamler.MetricFlow.IsTimeContinuousAt.restrict`). No order-connectedness is assumed.

`Bamler.MetricFlow.IsFutureContinuousAt.restrict` was promoted from main Codex's Section 7
WIP handoff (project notes), originally unaccepted;
independently re-elaborated and gated here. The past sibling is added for symmetry.
-/
open Set
namespace Bamler.MetricFlow
universe u
variable {I J : Set ℝ}

/-- Future continuity survives an arbitrary restriction of the time domain. -/
theorem IsFutureContinuousAt.restrict (F : MetricFlow.{u} I)
    (hJI : J ⊆ I) (t : J) (h : F.IsFutureContinuousAt ⟨t, hJI t.2⟩) :
    (F.restrict hJI).IsFutureContinuousAt t := by
  intro K hKJ h₀ μ hfin
  exact h K (fun x hx => ⟨hJI (hKJ hx).1, (hKJ hx).2⟩) h₀ μ hfin

/-- Past continuity survives an arbitrary restriction of the time domain. -/
theorem IsPastContinuousAt.restrict (F : MetricFlow.{u} I)
    (hJI : J ⊆ I) (t : J) (h : F.IsPastContinuousAt ⟨t, hJI t.2⟩) :
    (F.restrict hJI).IsPastContinuousAt t := by
  intro K hKJ h₀ μ hfin
  exact h K (fun x hx => ⟨hJI (hKJ hx).1, (hKJ hx).2⟩) h₀ μ hfin
end Bamler.MetricFlow
