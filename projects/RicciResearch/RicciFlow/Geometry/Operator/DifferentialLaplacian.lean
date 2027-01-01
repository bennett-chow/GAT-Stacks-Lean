/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Operator.HessianDivergence
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricDeriv
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Identities.Ricci

/-!
# The rough-minus-Ricci Laplacian on exact one-forms

This is an identity of actual covectors, obtained by tracing the covariant
Hessian identity. It is the spatial commutation required for scalar heat.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

/-- Differentiation commutes with the rough-minus-Ricci operator on functions. -/
theorem roughLap_differential_sub_ricci
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯) (x : M) :
    roughLap0SField g (duSec f f.contMDiff) x -
      covariantEndomorphismAction0S (duSec f f.contMDiff x) (ricciSharp g x) =
        differential1FormFun (laplacian (LeviCivita g) g f) x := by
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = fun _ : Fin 1 => v 0 := by
    funext i
    fin_cases i
    rfl
  change (roughLap0SField g (duSec f f.contMDiff) x -
    covariantEndomorphismAction0S (duSec f f.contMDiff x) (ricciSharp g x)) v =
      differential1FormFun (laplacian (LeviCivita g) g f) x v
  rw [hv, Tensor0SSpace.sub_apply]
  have h := hessian_divergence g f x (v 0)
  have hl : roughLap0SField g (duSec f f.contMDiff) x (fun _ : Fin 1 => v 0) =
      metricTraceFirstTwo0SAt g
        (nablaHessSec (metricCov g) (metricCov_smooth g) f f.contMDiff x)
        (fun _ : Fin 1 => v 0) := by
    rw [roughLap0SField_apply, roughLap0STensor_apply]
    rfl
  rw [hl, h]
  have hr : covariantEndomorphismAction0S (duSec f f.contMDiff x) (ricciSharp g x)
      (fun _ : Fin 1 => v 0) = metricRicciAt g x (vec2 (v 0) (gradientFun g f x)) := by
    simp only [covariantEndomorphismAction0S_apply, Fin.sum_univ_one]
    have he : Function.update (fun _ : Fin 1 => v 0) 0 (ricciSharp g x (v 0)) =
        fun _ : Fin 1 => ricciSharp g x (v 0) := by
      funext i
      fin_cases i
      simp
    rw [he, duSec_apply, differential1FormFun_apply_eq_mvfderiv]
    rw [metricRicciAt_apply_eq_ricciTensor]
    rw [← inner_gradientFun, inner_ricciSharp_right, ricciTensor_symm]
  rw [hr]
  exact add_sub_cancel_right _ _

end RicciFlow.Geometry.Operator
