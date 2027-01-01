/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Topology.MetricSpace.AsymptoticLipschitz

/-! Local Lipschitzness makes the neighborhood asymptotic slope finite. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]
theorem asymptoticLipschitz_ne_top_of_locallyLipschitz {f : X → ℝ}
    (hf : LocallyLipschitz f) (x : X) : asymptoticLipschitz f x ≠ ∞ := by
  obtain ⟨K, U, hU, hK⟩ := hf x
  obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.mp hU
  exact ne_top_of_le_ne_top ENNReal.coe_ne_top
    (asymptoticLipschitz_le_of_lipschitzOn hr (hK.mono hrU))
end Metric
