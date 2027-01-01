import IndexTheory.Analysis.SmoothFormL2Pairing
import DifferentialGeometry.Tensor.Exterior.Cochain

/-! # The degree factor in tensor and exterior formal adjoints

The alternating L² realization retains the inherited tensor metric. Its formal
adjoint for d therefore acquires the successor-degree factor. This conversion
does not assert geometric adjointness; it is the normalization used to transport
the integration-by-parts proof.
-/
noncomputable section
open Manifold DifferentialGeometry
open scoped Manifold ContDiff RealInnerProductSpace InnerProductSpace

namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- The tensor formal adjoint of exterior differentiation is `(k+1)` times
the exterior-metric adjoint. This includes degree zero. -/
theorem smoothFormToAlternatingL2_adjoint_iff (g : SmoothRiemannianMetric I M)
    {k : ℕ} (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1))
    (γ : DifferentialForm I M k) :
    ⟪smoothFormToAlternatingL2 g (k + 1) (DifferentialForm.exteriorDerivative α),
      smoothFormToAlternatingL2 g (k + 1) β⟫_ℝ =
      ⟪smoothFormToAlternatingL2 g k α,
        smoothFormToAlternatingL2 g k (((k + 1 : ℕ) : ℝ) • γ)⟫_ℝ ↔
    metricFormL2Inner g (DifferentialForm.exteriorDerivative α) β =
      metricFormL2Inner g α γ := by
  rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner,
    metricFormL2Inner_smul_right]
  have hfactor : (((k + 1).factorial : ℕ) : ℝ) ≠ 0 := by
    exact_mod_cast (k + 1).factorial_ne_zero
  have hf : (k.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * metricFormL2Inner g α γ) =
      (((k + 1).factorial : ℕ) : ℝ) * metricFormL2Inner g α γ := by
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring
  rw [hf]
  exact mul_right_inj' hfactor

end IndexTheory.Analysis
