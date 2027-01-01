/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TangentDiracRealSymbol
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian

/-! # Trace in every original metric frame -/

public section
noncomputable section
open Bundle TauCeti
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The trace is the metric diagonal sum in ANY original quadratic frame.
This uses its algebraic basis, without changing the original model norm. -/
theorem tangentMetric_trace_in_frame (s : TangentSpinLift I M) (x : M)
    (A : TangentSpace I x →ₗ[ℝ] TangentSpace I x)
    (e : (realCliffordForm 4 0).IsometryEquiv
      ((s.metric.inner x).toBilinForm.toQuadraticMap)) :
    LinearMap.trace ℝ (TangentSpace I x) A =
      ∑ i : Fin 4, s.metric.inner x (A (e (Pi.single i 1))) (e (Pi.single i 1)) := by
  let b := (Pi.basisFun ℝ (Fin 4)).map e.toLinearEquiv
  rw [LinearMap.trace_eq_matrix_trace ℝ b A]
  change (∑ i : Fin 4, LinearMap.toMatrix b b A i i) = _
  apply Finset.sum_congr rfl
  intro i _
  rw [LinearMap.toMatrix_apply]
  simp only [b, Module.Basis.map_apply, Pi.basisFun_apply, Module.Basis.map_repr,
    LinearEquiv.trans_apply, Pi.basisFun_repr]
  exact (bilin_positiveCliffordFrame_inverse_coordinate
    (s.metric.inner x).toBilinForm (s.metric.symm x) e (A (e (Pi.single i 1))) i).trans
      (s.metric.symm x _ _)

end Smoothability.TangentSpinLift
