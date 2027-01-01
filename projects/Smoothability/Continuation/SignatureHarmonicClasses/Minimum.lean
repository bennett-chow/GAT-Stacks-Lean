import Continuation.SignatureHarmonicClasses.Classes

/-! # Harmonic two-forms minimize the norm in their de Rham class -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [BoundarylessManifold I M]

/-- A closed representative and its harmonic representative satisfy the
Pythagorean identity for the actual integrated exterior metric. -/
theorem harmonicTwoForm_normSq_split (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (h : (metricHodgeLaplacianTwoForm g o).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker)
    (hclass : closedFormToDeRham 2 α = harmonicTwoFormToDeRham g o h) :
    metricFormL2Inner g (α : DifferentialForm I M 2) (α : DifferentialForm I M 2) =
      metricFormL2Inner g (h : DifferentialForm I M 2) (h : DifferentialForm I M 2) +
      metricFormL2Inner g ((α : DifferentialForm I M 2) - (h : DifferentialForm I M 2))
        ((α : DifferentialForm I M 2) - (h : DifferentialForm I M 2)) := by
  have hh := (metricHodgeLaplacianTwoForm_eq_zero_iff g o h).mp h.property
  obtain ⟨γ, hγ⟩ := (closedFormToDeRham_eq_iff 1 α ⟨h, hh.1⟩).mp hclass
  let β : DifferentialForm I M 2 := (α : DifferentialForm I M 2) - (h : DifferentialForm I M 2)
  have he : exteriorDerivative γ = β := hγ
  have hb : metricFormL2Inner g β (h : DifferentialForm I M 2) = 0 := by
    rw [← he, metricCodifferentialTwoForm_formalAdjoint, hh.2,
      metricFormL2Inner_zero_right]
  have hb' : metricFormL2Inner g (h : DifferentialForm I M 2) β = 0 := by
    rw [metricFormL2Inner_symm, hb]
  have ha : (α : DifferentialForm I M 2) = (h : DifferentialForm I M 2) + β := by
    dsimp [β]
    abel
  change metricFormL2Inner g (α : DifferentialForm I M 2) (α : DifferentialForm I M 2) =
    metricFormL2Inner g (h : DifferentialForm I M 2) (h : DifferentialForm I M 2) +
      metricFormL2Inner g β β
  conv_lhs => rw [ha]
  rw [metricFormL2Inner_add_left, metricFormL2Inner_add_right,
    metricFormL2Inner_add_right, hb, hb', add_zero, zero_add]

/-- A harmonic representative has minimal squared L² norm in its de Rham class. -/
theorem harmonicTwoForm_normSq_le (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (h : (metricHodgeLaplacianTwoForm g o).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker)
    (hclass : closedFormToDeRham 2 α = harmonicTwoFormToDeRham g o h) :
    metricFormL2Inner g (h : DifferentialForm I M 2) (h : DifferentialForm I M 2) ≤
      metricFormL2Inner g (α : DifferentialForm I M 2) (α : DifferentialForm I M 2) := by
  rw [harmonicTwoForm_normSq_split g o h α hclass]
  exact le_add_of_nonneg_right (metricFormL2Inner_self_nonneg g _)

/-- Equality in the harmonic minimum occurs only for that harmonic form itself. -/
theorem harmonicTwoForm_normSq_eq_iff (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4)
    (h : (metricHodgeLaplacianTwoForm g o).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) 2).ker)
    (hclass : closedFormToDeRham 2 α = harmonicTwoFormToDeRham g o h) :
    metricFormL2Inner g (α : DifferentialForm I M 2) (α : DifferentialForm I M 2) =
      metricFormL2Inner g (h : DifferentialForm I M 2) (h : DifferentialForm I M 2) ↔
        (α : DifferentialForm I M 2) = (h : DifferentialForm I M 2) := by
  rw [harmonicTwoForm_normSq_split g o h α hclass,
    add_eq_left, metricFormL2Inner_self_eq_zero, sub_eq_zero]

end IndexTheory
