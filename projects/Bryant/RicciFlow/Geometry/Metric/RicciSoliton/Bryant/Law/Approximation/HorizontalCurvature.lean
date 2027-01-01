/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Law.Approximation.ThreeDimensionalPinching
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Comparison.Frame
import DifferentialGeometry.Geometry.Curvature.OperatorRicci

/-! # Reconstructing the tangential curvature on a four-manifold

The three-dimensional curvature tensor is the restriction of the four-dimensional
tensor to the hyperplane. Its Ricci contraction differs from ambient Ricci by the
single normal curvature term. The sign change in the definition accounts for the
curvature convention in the algebraic reconstruction formula.
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₄ M] [IsManifold I₄ ∞ M] [T2Space M]
  (g : SmoothRiemannianMetric I₄ M) (x : M)
  (e : Module.Basis (Fin 4) ℝ (TangentSpace I₄ x))

/-- Full four-dimensional trace formula with an orthonormal basis indexed by `Fin 4`. -/
theorem ricci_eq_frame_trace (he : BryantComparison.IsMetricOrthonormal g x e)
    (u v : TangentSpace I₄ x) :
    ricciTensor g x u v = ∑ i, metricRm04StandardAt g x (e i) u v (e i) := by
  let σ : Fin (Module.finrank ℝ E₄) ≃ Fin 4 := finCongr finrank_euclideanSpace_fin
  have hc (i j) : g.inner x (e (σ i)) (e (σ j)) = if i = j then (1 : ℝ) else 0 := by
    rw [he (σ i) (σ j)]
    simp only [Equiv.apply_eq_iff_eq]
  rw [ricciTensor_eq_orthonormal_trace g x u v (fun i => e (σ i)) hc]
  calc
    _ = ∑ i, metricRm04StandardAt g x (e (σ i)) u v (e (σ i)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact (g.symm x _ _).trans (rm04_eq_inner_riem g x (e (σ i)) u v (e (σ i))).symm
    _ = _ := σ.sum_comp (fun i => metricRm04StandardAt g x (e i) u v (e i))

omit [T2Space M] in
/-- Algebraic restriction to the orthogonal hyperplane, in the sign convention
of the pinned three-dimensional reconstruction theorem. -/
def horizontalCurvature3 (i j k l : Fin 3) : ℝ :=
  -metricRm04StandardAt g x (e i.succ) (e j.succ) (e k.succ) (e l.succ)

/-- Three-dimensional reconstruction is available on the tangential restriction. -/
theorem horizontalCurvature3_symmetries :
    AlgebraicCurvatureSymmetries3 (horizontalCurvature3 g x e) := by
  have h : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  constructor
  · intro i j k l
    unfold horizontalCurvature3
    rw [h.anti_first (e j.succ)]
  · intro i j k l
    unfold horizontalCurvature3
    rw [h.anti_last (e i.succ) (e j.succ) (e l.succ)]
  · intro i j k l
    unfold horizontalCurvature3
    rw [h.pair_swap (e k.succ) (e l.succ)]

/-- The tangential Ricci tensor is ambient Ricci minus the normal sectional term. -/
theorem standardRicci3_horizontalCurvature3 (he : BryantComparison.IsMetricOrthonormal g x e)
    (i j : Fin 3) :
    standardRicci3 (horizontalCurvature3 g x e) i j = ricciTensor g x (e i.succ) (e j.succ) -
      metricRm04StandardAt g x (e 0) (e i.succ) (e j.succ) (e 0) := by
  have h : IsAlgCurvForm (metricRm04StandardAt g x) :=
    mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  rw [ricci_eq_frame_trace g x e he, Fin.sum_univ_succ]
  simp only [add_sub_cancel_left]
  unfold standardRicci3 horizontalCurvature3
  rw [Fin.sum_univ_three]
  repeat rw [← h.anti_last (e _) (e i.succ) (e j.succ)]

end BryantBlueprint
