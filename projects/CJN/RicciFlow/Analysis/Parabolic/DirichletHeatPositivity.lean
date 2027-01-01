/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.DirichletResolventPositivity
import RicciFlow.Analysis.Parabolic.DirichletHeatResolventApproximation
import Mathlib.MeasureTheory.Function.LpOrder

/-!
# Nonnegativity preservation by Dirichlet heat evolution

Each variational resolvent step preserves nonnegativity. The strong resolvent
approximation and the closed nonnegative cone in L² transfer this property to
the same spectral heat semigroup used in the interior kernel representation.
-/

noncomputable section
open Filter Topology

open Manifold MeasureTheory
open scoped Manifold ContDiff ENNReal
namespace DifferentialGeometry.Analysis.Parabolic.Dirichlet
open DifferentialGeometry.Integral.Measure
open Laplacian.WithBoundary.Dirichlet
variable {n : ℕ} [NeZero n]
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
variable (g : SmoothRiemannianMetric (modelWithCornersEuclideanHalfSpace n) M)
local notation "L2" => Lp ℝ 2 (riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g)

private theorem weightedResolvent_pow_nonneg (τ : ℝ) (hτ : 0 < τ) (k : ℕ) (f : L2)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g), 0 ≤ f x) :
    ∀ᵐ x ∂(riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g),
      0 ≤ (weightedResolventDirichletL2 g τ hτ ^ k) f x := by
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp]
    exact weightedResolventDirichletL2_nonneg g τ hτ _ ih

/-- Dirichlet heat evolution preserves almost-everywhere nonnegativity. -/
theorem dirichletHeatSemigroup_nonneg {t : ℝ} (ht : 0 ≤ t) (f : L2)
    (hf : ∀ᵐ x ∂(riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g), 0 ≤ f x) :
    ∀ᵐ x ∂(riemannianVolumeMeasure (modelWithCornersEuclideanHalfSpace n) M g),
      0 ≤ dirichletHeatSemigroup g t f x := by
  rcases ht.eq_or_lt with hzero | hpos
  · rw [← hzero, (dirichletHeatSemigroup g).apply_zero, ContinuousLinearMap.id_apply]
    exact hf
  · apply (Lp.coeFn_nonneg _).mpr
    apply le_of_tendsto_of_tendsto' tendsto_const_nhds
      (tendsto_dirichletHeatBackwardEuler g t hpos f)
    intro j
    exact (Lp.coeFn_nonneg _).mp
      (weightedResolvent_pow_nonneg g _ (by positivity) (j + 1) f hf)
end DifferentialGeometry.Analysis.Parabolic.Dirichlet
