/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.RegularPartHeatKernelPositive
import RicciFlow.Bamler.MetricFlow.SmoothConvergence

/-!
# Positivity of the heat kernel in the setting of Section 9.4

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023, Theorem 9.12(f)
(`Thm_regular_part_XX_f`, `synthflow31-arxiv-2.tex` l.4982–4988) and Definition 9.14
(l.5000–5002), for the flows of the standing assumptions of Section 9.4
(`SmoothConvergence.Setting`). Lane F-912f, step 2. This corollary is kept apart from
`RegularPartHeatKernelPositive` so that that module stays low in the import graph.

## Main results

- `SmoothConvergence.Setting.regularPartHeatKernel_pos`: in the §9.4 setting, the heat kernel of
  every flow `X^i`, `i ∈ ℕ ∪ {∞}`, is positive on its domain. The pairs are fully defined over
  left-open intervals, so `Bamler.MetricFlowPair.regularPartHeatKernel_pos` applies.

## Labels

- C (given the `Setting` hypotheses): `SmoothConvergence.Setting.regularPartHeatKernel_pos`.
  Positivity for a bare metric flow is false in general (see `RegularPartHeatKernelPositive`).
-/

open Set
open scoped NNReal

namespace Bamler.MetricFlow.SmoothConvergence

universe u v

variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)} {A : Set ℝ}
  {C : MetricFlow.Correspondence.{u, v} (fun o => (P o).flow) A} {J : Set ℝ}

/-- **Journal Theorem 9.12(f) with `ℝ₊ = (0, ∞)` in the setting of Section 9.4.** For every
`o ∈ ℕ ∪ {∞}`, the heat kernel of `X^o` is positive at `(x;y)` for `y ∈ R^o` and
`𝔱(y) < 𝔱(x)`. -/
theorem Setting.regularPartHeatKernel_pos {H : ℝ≥0} (hS : Setting P C J H) (o : Option ℕ)
    {x y : (P o).flow.SpaceTime} (hy : y ∈ (P o).flow.regularPart)
    (hyx : (y.time : ℝ) < x.time) : 0 < (P o).flow.regularPartHeatKernel x y := by
  have heq : (P o).times = I o := (P o).subset.antisymm (hS.fullyDefined o)
  refine (P o).regularPartHeatKernel_pos (hS.ordConnected_times o) (fun t ht => ?_) hy hyx
  rw [heq] at ht ⊢
  exact hS.leftOpen o t ht

end Bamler.MetricFlow.SmoothConvergence
