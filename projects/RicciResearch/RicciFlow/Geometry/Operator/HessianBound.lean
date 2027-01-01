/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.TensorForm
import DifferentialGeometry.Geometry.Metric.QuadraticBounds.TimeSlab

/-! A uniform intrinsic quadratic bound for the Hessian of a smooth
scalar function on a closed manifold. -/

noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Operator

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- Compactness bounds the actual scalar Hessian relative to the metric,
uniformly over all points and tangent vectors. -/
theorem exists_hessFun_abs_le_metric (g : SmoothRiemannianMetric I M)
    (f : C^∞⟮I, M; ℝ⟯) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x (v : TangentSpace I x),
      |hessFun g f x v v| ≤ C * g.inner x v v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A := hessianSec (metricCov g) (metricCov_smooth g) f f.contMDiff
  let F (p : MetricUnitTangent g) : ℝ := quad02 (A (MetricUnitTangent.base p))
    (MetricUnitTangent.vec p)
  have hF : Continuous F := metricUnit_quadCont g A
  obtain ⟨B, hB⟩ := ((metricUnit_compact g).image hF).isBounded.exists_norm_le
  have hb (p : MetricUnitTangent g) : |F p| ≤ max B 0 :=
    (hB (F p) (mem_image_of_mem F (mem_univ p))).trans (le_max_left _ _)
  have hbound := unitAbsBound_to_all g A hb
  refine ⟨max B 0, le_max_right _ _, fun x v => ?_⟩
  have he : quad02 (A x) v = hessFun g f x v v := by
    rw [← hessianSec_metricCov_eq_hessFun g f.contMDiff x v v]
    change A x (fun _ => v) = A x (vec2 v v)
    congr 1
    funext i
    fin_cases i <;> rfl
  rw [← he]
  exact hbound x v

end RicciFlow.Geometry.Operator
