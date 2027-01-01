/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Connection.ChartBridge.Metric.InverseGram

/-! # Riemannian tensor norm in a fixed chart frame -/

noncomputable section
open Bundle Manifold
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry.Tensor.Coordinates DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The Riemannian squared norm of any covariant tensor equals the inverse-Gram
contraction of its components in a fixed chart frame. No regularity of the tensor
is needed, and the rank and dimension may be zero. -/
theorem normSq0S_eq_chart_components (g : SmoothRiemannianMetric I M)
    (α x : M) (hx : x ∈ (chartAt H α).source) (r : ℕ) (A : Tensor0SSpace r I x) :
    normSq0S g x r A =
      ∑ s : Fin r → Fin (Module.finrank ℝ E), ∑ t : Fin r → Fin (Module.finrank ℝ E),
        (∏ j : Fin r, chartInvGramMatrix g α x (s j) (t j)) *
          A (fun j => chartBasisVecFiber (I := I) α (s j) x) *
          A (fun j => chartBasisVecFiber (I := I) α (t j) x) := by
  have hb : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  rw [normSq0S_eq_coord g x r (chartBasisFamily (I := I) α hb) _
    (chartInvGram_inverse g α hb)]
  simp only [coordInner0S, tensor0SComponent, chartBasisFamily_apply]

end DifferentialGeometry.Tensor0SBundle
