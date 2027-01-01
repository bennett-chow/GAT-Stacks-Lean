/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedExcessSupportPartition

/-! # Support of the directional derivative of the summed physical seed -/
noncomputable section
open Set Function DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Taking the directional derivative of the assembled seed, before taking
absolute value, introduces no support beyond the transported compact cores. -/
theorem closedChart_absolute_directional_support_of_finite_sum
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N]
    {J : Type*} [Fintype J] {X : J → Type*} [∀ j, TopologicalSpace (X j)]
    (G : SmoothRiemannianMetric 𝓘(ℝ, E) N) (a : ∀ j, X j → N)
    (ca : ∀ j, Continuous (a j)) (ia : ∀ j, Injective (a j))
    (f : ∀ j, X j → ℝ) (cf : ∀ j, HasCompactSupport (f j)) (Y : N → ℝ) :
    let F (y : N) := ∑ j, (a j).extend (f j) 0 y
    support (fun y => |G.inner y (gradientFun G Y y) (gradientFun G F y)|) ⊆
      ⋃ j, a j '' tsupport (f j) := by
  classical
  intro F
  let S := ⋃ j, a j '' tsupport (f j)
  have closed : IsClosed S := isClosed_iUnion_of_finite fun j => ((cf j).image (ca j)).isClosed
  have incl : tsupport F ⊆ S := by
    apply closure_minimal _ closed
    intro y hy
    by_contra outside
    apply hy
    apply Finset.sum_eq_zero
    intro j _
    have absent : y ∉ tsupport ((a j).extend (f j) 0) := by
      rw [(cf j).tsupport_extend_zero (ca j) (ia j)]
      exact fun inside => outside (mem_iUnion.mpr ⟨j,inside⟩)
    exact image_eq_zero_of_notMem_tsupport absent
  intro y hy
  by_contra outside
  have off : y ∉ tsupport F := fun h => outside (incl h)
  apply hy
  change |G.inner y (gradientFun G Y y) (gradientFun G F y)| = 0
  rw [RicciFlow.Geometry.Operator.gradientFun_eq_zero_of_notMem_tsupport G off]
  simp only [map_zero,abs_zero]

end RicciFlow.VolumeDichotomy
