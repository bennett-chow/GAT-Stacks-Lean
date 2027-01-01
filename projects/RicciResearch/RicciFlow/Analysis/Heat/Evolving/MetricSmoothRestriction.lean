/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-!
# Restriction of local metric smoothness to a closed subinterval
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold DifferentialGeometry
open scoped Topology ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
/-- Local smooth extensions restrict without assuming an equation outside the smaller slab. -/
theorem MetricFamilyLocallySmoothOn.mono {g : ℝ → SmoothRiemannianMetric I M} {a b c d : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) (hac : a ≤ c) (hdb : d ≤ b) :
    MetricFamilyLocallySmoothOn g c d := by
  intro p hp
  obtain ⟨U,hU,l,hl,heq⟩ := hg p ⟨⟨hac.trans hp.1.1,hp.1.2.trans hdb⟩,hp.2⟩
  exact ⟨U,hU,l,hl,fun z hz htime => heq z hz
    ⟨⟨hac.trans htime.1.1,htime.1.2.trans hdb⟩,htime.2⟩⟩
end RicciFlow.Analysis.Heat.Evolving
