/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ForwardHeat

/-!
# Restricting heat flows to a subset of times

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Definitions 3.5
(restriction), 3.8 (heat flows) and 3.13 (conjugate heat flows). The heat flows and conjugate
heat flows of a metric flow over `I` restrict to heat flows and conjugate heat flows of its
restriction `F.restrict hJI` to any `J ⊆ I`: both are families indexed by the times, subject to
conditions on pairs of times.

`ConjugateHeatFlow.restrict` is in `HeatFlow`; this file adds the forward analogue
`HeatFlow.restrict` and the evaluation lemmas of both.
-/

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- Restrict a forward heat flow to any subset of times. -/
noncomputable def HeatFlow.restrict (F : MetricFlow.{u} I) (v : F.HeatFlow) {J : Set ℝ}
    (hJI : J ⊆ I) : (F.restrict hJI).HeatFlow where
  value t := v.value ⟨t, hJI t.property⟩
  integrable s t hst x := v.integrable ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst x
  reproduction s t hst x := v.reproduction ⟨s, hJI s.property⟩ ⟨t, hJI t.property⟩ hst x

/-- The values of a restricted heat flow are the values of the heat flow. -/
@[simp] theorem HeatFlow.restrict_value (F : MetricFlow.{u} I) (v : F.HeatFlow) {J : Set ℝ}
    (hJI : J ⊆ I) (t : J) :
    (v.restrict F hJI).value t = v.value ⟨t, hJI t.property⟩ :=
  rfl

/-- The measures of a restricted conjugate heat flow are the measures of the conjugate heat
flow. -/
@[simp] theorem ConjugateHeatFlow.restrict_probability (F : MetricFlow.{u} I)
    (μ : F.ConjugateHeatFlow) {J : Set ℝ} (hJI : J ⊆ I) (t : J) :
    (μ.restrict F hJI).probability t = μ.probability ⟨t, hJI t.property⟩ :=
  rfl

end Bamler.MetricFlow
