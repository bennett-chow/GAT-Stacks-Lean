/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Solution.Basic
import DifferentialGeometry.Geometry.Metric.Family.Continuity

/-! # Joint metric regularity under exact backward-time reflection -/
set_option autoImplicit false
noncomputable section
open Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Flow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The actual solution metric remains jointly smooth on any time set whose
reflection lies in the source regular interval, including closed subslabs. -/
theorem contMDiffOn_reverse_solution_metric {D : RealTimeInterval}
    (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S) (T : ℝ)
    {J : Set ℝ} (hJ : ∀ r ∈ J, T - r ∈ D.regular) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (S.base.metric (T - p.1)).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ) := by
  have hg := hS.smoothMetric.metricCLMSection_contMDiffOn (J := D.regular) Subset.rfl
  have hmap : MapsTo (fun p : ℝ × M => (T - p.1, p.2))
      (J ×ˢ (univ : Set M)) (D.regular ×ˢ (univ : Set M)) :=
    fun p hp => ⟨hJ p.1 hp.1, mem_univ p.2⟩
  exact hg.comp ((contMDiffOn_const.sub contMDiffOn_fst).prodMk contMDiffOn_snd) hmap

end RicciFlow.Geometry.Flow
