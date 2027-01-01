/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.ClosedSetComparison
import RicciFlow.Analysis.Heat.Evolving.KernelMeasure

/-!
# Minimum principle for a supplied kernel on closed spatial sets
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle Manifold MeasureTheory DifferentialGeometry
open scoped Topology ContDiff
open DifferentialGeometry.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
/-- A heat evolution from one supplied kernel is bounded below on any closed
spatial set by its initial and topological-boundary values. -/
theorem kernelEvolution_minimum_on_closed
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s t L : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b)
    (φ : M → ℝ) (hφ : Continuous φ) {Ω : Set M} (hΩ : IsClosed Ω)
    (hinit : ∀ x ∈ Ω, L ≤ φ x)
    (hboundary : ∀ r ∈ Icc s t, ∀ x ∈ frontier Ω, L ≤ kernelEvolution g K s φ r x) :
    ∀ r ∈ Icc s t, ∀ x ∈ Ω, L ≤ kernelEvolution g K s φ r x := by
  rcases hst.eq_or_lt with he|he
  · subst t
    intro r hr x hx
    have hr' : r = s := le_antisymm hr.2 hr.1
    simpa only [hr',kernelEvolution_self] using hinit x hx
  have hu := hK.solvesContinuousData s ⟨has,he.trans_le htb⟩ φ hφ
  apply compact_heat_minimum_on_closed g hΩ
    (hu.continuous.mono (fun p hp => ⟨⟨hp.1.1,hp.1.2.trans htb⟩,mem_univ p.2⟩))
    (fun r hr x _ => (hu.equation r ⟨hr.1,hr.2.trans_le htb⟩ x).differentiableAt)
    (fun r hr x _ => (hu.spatialC2 r ⟨hr.1,hr.2.trans_le htb⟩).contMDiffAt)
  · intro r hr x hx
    unfold DifferentialGeometry.Analysis.Parabolic.heatOperator
    rw [(hu.equation r ⟨hr.1,hr.2.trans_le htb⟩ x).deriv]
    simp only [sliceLaplacian,sub_self,le_refl]
  · simpa only [kernelEvolution_self] using hinit
  · exact hboundary
end RicciFlow.Analysis.Heat.Evolving
