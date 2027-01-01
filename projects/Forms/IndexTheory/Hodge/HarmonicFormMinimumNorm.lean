import IndexTheory.Hodge.HarmonicFormCohomology

/-! # Minimum-norm harmonic representatives in every degree

The norm is the actual exterior L² pairing and the class is the existing de Rham
class. No connectedness, orientation or positive-dimension hypothesis is used.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M] [I.Boundaryless]

private theorem harmonicRepresentative_pairing_difference
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : (metricHodgeLaplacian g k).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker)
    (hc : closedFormToDeRham k α = harmonicFormToDeRham g k h) :
    metricFormL2Inner g ((α : DifferentialForm I M k) - (h : DifferentialForm I M k)) h = 0 := by
  rw [harmonicFormToDeRham_apply] at hc
  cases k with
  | zero =>
    have he := DeRham.closedFormToDeRham_zero_injective hc
    have hv := congrArg (fun β : (exteriorDerivativeLinearMap (IM := I) (M := M) 0).ker =>
      (β : DifferentialForm I M 0)) he
    rw [hv, sub_self, metricFormL2Inner_zero_left]
  | succ k =>
    obtain ⟨β, hβ⟩ := (closedFormToDeRham_eq_iff k _ _).mp hc
    have hδ := ((metricHodgeLaplacian_succ_eq_zero_iff g k h).mp h.property).2
    rw [← hβ, metricFormL2Inner_exteriorDerivative, hδ, metricFormL2Inner_zero_right]

/-- The squared norm of any representative is the squared norm of its harmonic
representative plus the squared norm of their difference. -/
theorem harmonicRepresentative_normSq_eq
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : (metricHodgeLaplacian g k).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker)
    (hc : closedFormToDeRham k α = harmonicFormToDeRham g k h) :
    metricFormL2Inner g (α : DifferentialForm I M k) α =
      metricFormL2Inner g (h : DifferentialForm I M k) h +
        metricFormL2Inner g ((α : DifferentialForm I M k) - (h : DifferentialForm I M k)) ((α : DifferentialForm I M k) - (h : DifferentialForm I M k)) := by
  have he := harmonicRepresentative_pairing_difference g k h α hc
  have he' : metricFormL2Inner g (h : DifferentialForm I M k) ((α : DifferentialForm I M k) - (h : DifferentialForm I M k)) = 0 := by
    rw [metricFormL2Inner_symm, he]
  have hs : (α : DifferentialForm I M k) = (h : DifferentialForm I M k) + ((α : DifferentialForm I M k) - (h : DifferentialForm I M k)) := by abel
  conv_lhs => rw [hs, metricFormL2Inner_add_left, metricFormL2Inner_add_right,
    metricFormL2Inner_add_right, he, he', add_zero, zero_add]

/-- A harmonic form has minimum exterior L² norm in its existing de Rham class. -/
theorem harmonicRepresentative_minimum_normSq
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : (metricHodgeLaplacian g k).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker)
    (hc : closedFormToDeRham k α = harmonicFormToDeRham g k h) :
    metricFormL2Inner g (h : DifferentialForm I M k) h ≤
      metricFormL2Inner g (α : DifferentialForm I M k) α := by
  rw [harmonicRepresentative_normSq_eq g k h α hc]
  exact le_add_of_nonneg_right (metricFormL2Inner_self_nonneg g _)

/-- Equality in the minimum-norm property determines the representative itself. -/
theorem harmonicRepresentative_normSq_eq_iff
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : (metricHodgeLaplacian g k).ker)
    (α : (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker)
    (hc : closedFormToDeRham k α = harmonicFormToDeRham g k h) :
    metricFormL2Inner g (α : DifferentialForm I M k) α =
      metricFormL2Inner g (h : DifferentialForm I M k) h ↔
        (α : DifferentialForm I M k) = h := by
  rw [harmonicRepresentative_normSq_eq g k h α hc, add_eq_left,
    metricFormL2Inner_self_eq_zero, sub_eq_zero]

end IndexTheory
