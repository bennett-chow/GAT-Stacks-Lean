/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracChartOperator

/-! # Support locality of the original chart Dirac expression -/
public section
noncomputable section
open scoped Manifold ContDiff Topology Matrix
namespace Smoothability.TangentSpinLift
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (s : TangentSpinLift I M)

/-- The original chart expression vanishes off the genuine support of its
input: both the value and its derivative vanish there, not merely the value. -/
theorem spinorDiracChartOperator_eq_zero_of_notMem_tsupport (a b : M)
    (φ : F → Fin 4 → ℂ) {y : F} (hy : y ∉ tsupport φ) :
    s.spinorDiracChartOperator a b φ y = 0 := by
  simp only [spinorDiracChartOperator, fderiv_of_notMem_tsupport ℝ hy,
    image_eq_zero_of_notMem_tsupport hy, map_zero, zero_apply, add_zero, Matrix.mulVec_zero,
    smul_zero, Finset.sum_const_zero]

/-- No extension of actual coefficients across a chart boundary is needed
for the original first-order expression to preserve support. -/
theorem tsupport_spinorDiracChartOperator_subset (a b : M) (φ : F → Fin 4 → ℂ) :
    tsupport (s.spinorDiracChartOperator a b φ) ⊆ tsupport φ := by
  apply closure_minimal ?_ isClosed_closure
  intro y hy
  by_contra hn
  exact hy (s.spinorDiracChartOperator_eq_zero_of_notMem_tsupport a b φ hn)

end Smoothability.TangentSpinLift
