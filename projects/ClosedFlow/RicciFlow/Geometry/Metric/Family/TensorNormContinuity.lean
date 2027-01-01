/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import RicciFlow.Geometry.Metric.Family.TensorNorm

/-! # Joint continuity of the squared norm of a tensor family -/

set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The squared norm is jointly continuous on the time domain and manifold
when the metric and tensor families are continuous there. -/
theorem continuousOn_normSq0S_family
    {s : ℕ} {J : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (A : (t : ℝ) → (x : M) → Tensor0SSpace s I x)
    (hg : tensor0SFamilyContinuousOnSet 2 J (fun t x => metricTensorField (g t) x))
    (hA : tensor0SFamilyContinuousOnSet s J A) :
    ContinuousOn (fun z : ℝ × M => normSq0S (g z.1) z.2 s (A z.1 z.2)) (J ×ˢ univ) := by
  have hc := continuous_normSq0S_family g A hg hA
  rw [continuousOn_iff_continuous_domRestrict]
  let pull : {z : ℝ × M // z ∈ J ×ˢ univ} → {t : ℝ // t ∈ J} × M :=
    fun z => (⟨z.1.1, z.2.1⟩, z.1.2)
  have hpull : Continuous pull :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun z => z.2.1)).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hc.comp hpull

end DifferentialGeometry.Tensor0SBundle
