/-
Copyright (c) 2026 Ayush Khaitan. All rights reserved.
No license is granted by this file.
Authors: Ayush Khaitan (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.SupportRestriction
import RicciFlow.Bamler.MetricFlow.Concentration
import RicciFlow.MeasureTheory.MetricVariance.Isometry

/-!
# Concentration of the metric flow on its support
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

universe u

namespace Bamler.MetricFlow

variable {I : Set ℝ} (F : MetricFlow.{u} I)

/-- Support restriction preserves the extended independent-pair variance exactly. -/
theorem supportFlow_metricVariance (s t : I) (hst : s ≤ t)
    (x y : F.supportFlow.Slice t) :
    metricVariance (F.supportFlow.kernel s t hst x) (F.supportFlow.kernel s t hst y) =
      metricVariance (F.kernel s t hst x.val) (F.kernel s t hst y.val) := by
  exact (metricVariance_map_isometry (F.supportFlow.kernel s t hst x)
    (F.supportFlow.kernel s t hst y) (F.supportFlow_isometry s)).symm.trans
      (congrArg₂ metricVariance (F.supportFlow_map_kernel s t hst x)
        (F.supportFlow_map_kernel s t hst y))

/-- An H-concentrated flow induces an H-concentrated support flow, with the same
constant and without imposing moment conditions. -/
theorem IsHConcentrated.supportFlow {H : ℝ≥0} (hF : F.IsHConcentrated H) :
    F.supportFlow.IsHConcentrated H := by
  intro s t hst x y
  exact (F.supportFlow_metricVariance s t hst x y).le.trans (hF s t hst x.val y.val)

end Bamler.MetricFlow
