/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.IntrinsicLimitConcentration
import RicciFlow.Bamler.MetricFlow.KernelFlowCompactnessBallMass

/-!
# Almost always intrinsic limits, as printed (former names)

Bamler, *Compactness theory of the space of super Ricci flows*, Invent. Math. 233 (2023),
Theorem 8.3, p. 1237 (arXiv 2008.09298v2, `Thm_intrinsic_limit`).

This module introduced the printed form of journal Theorem 8.3, without the moment hypothesis
`hmom` of the repository's first form, under primed names. The printed forms now carry the
unprimed names, with their proofs:
`MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic` and its pointwise core and
limit step (`IntrinsicLimit`), and
`MetricFlowPair.ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable`
(`IntrinsicLimitConcentration`). The first forms with `hmom` are
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_hmom` and
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable_of_hmom` (deprecated).

The primed names of the main theorems remain as deprecated aliases with unchanged statements:
* `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic'`;
* `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable'`.
-/

open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology

universe u v

namespace Bamler.MetricFlowPair

/-- **Journal Theorem 8.3** as printed: the former name of
`ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic`. -/
@[deprecated (since := "2026-10-31")]
alias ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic' :=
  ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic

/-- **Journal Theorem 8.3 with concentration of the limit derived**, without a moment hypothesis:
the former name of `ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable`. -/
@[deprecated (since := "2026-10-31")]
alias ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable' :=
  ConvergesWithinOnCompacts.isAlmostAlwaysIntrinsic_of_separable

end Bamler.MetricFlowPair
