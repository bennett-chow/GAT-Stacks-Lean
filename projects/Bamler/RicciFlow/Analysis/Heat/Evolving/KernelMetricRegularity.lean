/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelContract

/-! # Interior smoothness from the original local metric extension hypothesis -/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold
open scoped ContDiff Topology Manifold
open DifferentialGeometry
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On the interior of the original slab, the actual metric coefficients are
jointly smooth. The conclusion says nothing about off-slab values. -/
theorem MetricFamilyLocallySmoothOn.contMDiffOn_interior
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    (hg : MetricFamilyLocallySmoothOn g a b) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (Ioo a b ×ˢ univ) := by
  intro p hp
  obtain ⟨U, hU, l, hl, he⟩ := hg p ⟨⟨hp.1.1.le, hp.1.2.le⟩, hp.2⟩
  apply ((hl.contMDiffAt hU).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hU, (isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hq hqab
  rw [he q hq ⟨⟨hqab.1.1.le, hqab.1.2.le⟩, hqab.2⟩]

end RicciFlow.Analysis.Heat.Evolving
