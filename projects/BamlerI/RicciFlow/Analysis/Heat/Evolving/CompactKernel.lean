/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.Kernel
import RicciFlow.Analysis.Heat.Evolving.KernelRestriction

/-!
# A fixed heat kernel for a closed evolving metric

Choose the kernel once from the proved existence theorem. All consumer constructions
can use this same function. Uniqueness and compatibility with a smaller time slab are
asserted only on the positive-gap domain; values outside that domain are unspecified.
-/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open scoped ContDiff Manifold
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- One fixed choice of the proved closed evolving kernel. Only its values at
`a ≤ s < t ≤ b` have mathematical significance. -/
def compactHeatKernel (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) : KernelFunction M :=
  (exists_unique_evolving_heat_kernel a b hab g hg).choose

/-- The selected kernel has every field of the original canonical contract. -/
theorem isEvolvingHeatKernel_compactHeatKernel
    (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b) :
    IsEvolvingHeatKernel g a b (compactHeatKernel g hab hg) :=
  (exists_unique_evolving_heat_kernel a b hab g hg).choose_spec.1

/-- Any supplied full kernel agrees with the selected kernel on the exact valid domain. -/
theorem compactHeatKernel_unique (g : ℝ → SmoothRiemannianMetric I M) {a b : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K) :
    EqOn (kernelUncurry K) (kernelUncurry (compactHeatKernel g hab hg))
      (kernelDomain M a b) :=
  (exists_unique_evolving_heat_kernel a b hab g hg).choose_spec.2 K hK

/-- Selecting on a smaller slab preserves the original kernel at every valid
positive gap in that slab, including its two outer endpoints. -/
theorem compactHeatKernel_eq_on_restrict
    (g : ℝ → SmoothRiemannianMetric I M) {a b c d : ℝ}
    (hab : a < b) (hg : MetricFamilyLocallySmoothOn g a b)
    (hac : a ≤ c) (hcd : c < d) (hdb : d ≤ b) :
    EqOn (kernelUncurry (compactHeatKernel g hab hg))
      (kernelUncurry (compactHeatKernel g hcd (hg.mono hac hdb))) (kernelDomain M c d) :=
  compactHeatKernel_unique g hcd (hg.mono hac hdb)
    ((isEvolvingHeatKernel_compactHeatKernel g hab hg).restrict hg hac hcd hdb)

end RicciFlow.Analysis.Heat.Evolving
