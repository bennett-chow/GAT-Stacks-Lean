/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.InnerProductSpace.ExteriorPowerNorm
import RicciFlow.Geometry.Operator.DifferentialCotangentGradient
import DifferentialGeometry.Geometry.Metric.MetricFiberData.Topology

/-! # Gradient Gram determinants and actual cotangent exterior norms

This is the cotangent exterior identity underlying the Gram normalization in
Bamler, arXiv:2009.03243v2, §17.2, `eq_omega_l_def` and the proof of
`Lem_transformation_estimates`. The identification with iterated tangent-space
alternating differential forms is a separate transport statement.
-/

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The square root of the actual gradient Gram determinant of any prefix equals
its actual cotangent exterior Hilbert norm, with both metric structures induced
by the same cotangent metric. Empty, dependent and overdimensioned prefixes are
included, and the functions need no additional regularity. -/
theorem prefix_gradient_gram_sqrt_eq_cotangent_exterior_norm
    (g : SmoothRiemannianMetric I M) {k l : ℕ}
    (f : Fin k → M → ℝ) (hl : l ≤ k) (x : M) :
    Real.sqrt (Matrix.of (fun i j : Fin l =>
      g.inner x
        (gradientFun g (f (Fin.castLE hl i)) x)
        (gradientFun g (f (Fin.castLE hl j)) x))).det =
    (let D := cotangentMetricData (I := I) g x
     letI : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
       D.toNormedAddCommGroupOfTopology
     letI : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
       D.toInnerProductSpaceOfTopology
     ‖exteriorPower.ιMulti ℝ l
       (fun i => differential1FormFun (I := I) (f (Fin.castLE hl i)) x)‖) := by
  let D := cotangentMetricData (I := I) g x
  let : NormedAddCommGroup (Tensor0SSpace 1 I x) :=
    D.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (Tensor0SSpace 1 I x) :=
    D.toInnerProductSpaceOfTopology
  have hgram :
      Matrix.gram ℝ (fun i : Fin l =>
        differential1FormFun (I := I) (f (Fin.castLE hl i)) x) =
      Matrix.of (fun i j : Fin l => g.inner x
        (gradientFun g (f (Fin.castLE hl i)) x)
        (gradientFun g (f (Fin.castLE hl j)) x)) := by
    ext i j
    exact (differential1FormFun_sharp_inner_apply g
      (f (Fin.castLE hl i)) (f (Fin.castLE hl j)) x).2.1
  rw [exteriorPower.norm_ιMulti_eq_sqrt_det_gram, hgram]

end DifferentialGeometry.Geometry.Operator
