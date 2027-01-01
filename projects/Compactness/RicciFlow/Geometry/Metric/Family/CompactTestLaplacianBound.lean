/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Metric.Family.Regularity.JointDifferentialOperator
import DifferentialGeometry.Geometry.Operator.CutoffSupport
import Mathlib.Analysis.Normed.Group.Bounded

/-! # One Laplacian bound for a fixed compact test on a whole closed time slab -/

noncomputable section
open Set DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Metric.Family
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A fixed compact smooth test has one global Laplacian bound uniform over the
whole compact time set, including its endpoints. Local metric extension witnesses
supply joint coefficient smoothness; compact support handles the noncompact space. -/
theorem exists_uniform_abs_laplacian_bound_of_compact_test
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hJ : IsCompact J) (hJdiff : UniqueDiffOn ℝ J) (hg : LocallySmoothOn g J)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ J, ∀ x,
      |laplacian (LeviCivita (g t)) (g t) f x| ≤ A := by
  have hcont := leviCivitaLaplacian_continuousOn_of_contMDiffOn g hg.contMDiffOn hJdiff hf
  have hsmall := hcont.mono (Set.prod_mono (subset_refl J) (subset_univ (tsupport f)))
  obtain ⟨A, hA⟩ := (hJ.prod hc).exists_bound_of_continuousOn hsmall
  refine ⟨max A 0, le_max_right _ _, fun t ht x => ?_⟩
  by_cases hx : x ∈ tsupport f
  · have hb : |laplacian (LeviCivita (g t)) (g t) f x| ≤ A := by
      simpa only [Real.norm_eq_abs] using hA (t, x) ⟨ht, hx⟩
    exact hb.trans (le_max_left _ _)
  · have hz := (laplacian_gradient_eq_zero_of_eventuallyEq_const
      (LeviCivita (g t)) (g t) (notMem_tsupport_iff_eventuallyEq.mp hx)).1
    rw [hz, abs_zero]
    exact le_max_right _ _
end RicciFlow.Geometry.Metric.Family
