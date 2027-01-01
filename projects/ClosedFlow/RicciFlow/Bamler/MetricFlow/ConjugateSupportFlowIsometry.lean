/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConjugateSupportPair
import RicciFlow.Bamler.MetricFlow.SupportFlowIsometry

/-! # Support inclusions as actual flow isometries on full-support time subsets -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
universe u
namespace Bamler.MetricFlowPair
variable {I J : Set ℝ} {F : MetricFlow.{u} I}

/-- Support inclusion identifies the flows on exactly the times where the original
conjugate probabilities have full support. -/
def ofConjugateHeatFlowSupportFlowIsometry (μ : F.ConjugateHeatFlow)
    (hJ : J ⊆ I)
    (hfull : ∀ t : J, (μ.probability ⟨t, hJ t.2⟩ : Measure (F.Slice ⟨t, hJ t.2⟩)).support = univ) :
    MetricFlow.FlowIsometry ((ofConjugateHeatFlowSupport μ).flow.restrict hJ)
      (F.restrict hJ) where
  slice t := ofConjugateHeatFlowSupportSliceIsometry μ ⟨t, hJ t.2⟩ (hfull t)
  map_kernel s t hst x :=
    ofConjugateHeatFlowSupport_map_kernel μ ⟨s, hJ s.2⟩ ⟨t, hJ t.2⟩ hst x
end Bamler.MetricFlowPair
