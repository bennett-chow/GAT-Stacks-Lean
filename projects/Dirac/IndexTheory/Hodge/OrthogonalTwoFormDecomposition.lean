import IndexTheory.Integration.FormalAdjointTwoForm

/-! # Orthogonality and uniqueness of the smooth two-form Hodge summands -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- Harmonic, exact and coexact smooth two-forms satisfy the geometric
Pythagorean identity. Existence of such a decomposition is a separate theorem. -/
theorem harmonic_exact_coexact_twoForm_normSq
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (h : DifferentialForm I M 2) (hh : metricHodgeLaplacianTwoForm g o h = 0)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 3) :
    metricFormL2Inner g (h + exteriorDerivative α + metricCodifferentialThreeForm g o β)
      (h + exteriorDerivative α + metricCodifferentialThreeForm g o β) =
    metricFormL2Inner g h h +
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative α) +
      metricFormL2Inner g (metricCodifferentialThreeForm g o β)
        (metricCodifferentialThreeForm g o β) := by
  have hz := (metricHodgeLaplacianTwoForm_eq_zero_iff g o h).mp hh
  have he : metricFormL2Inner g (exteriorDerivative α) h = 0 := by
    rw [metricCodifferentialTwoForm_formalAdjoint, hz.2, metricFormL2Inner_zero_right]
  have he' : metricFormL2Inner g h (exteriorDerivative α) = 0 := by
    rw [metricFormL2Inner_symm, he]
  have hc : metricFormL2Inner g h (metricCodifferentialThreeForm g o β) = 0 := by
    rw [← metricCodifferentialThreeForm_formalAdjoint, hz.1, metricFormL2Inner_zero_left]
  have hc' : metricFormL2Inner g (metricCodifferentialThreeForm g o β) h = 0 := by
    rw [metricFormL2Inner_symm, hc]
  have hec := metricFormL2Inner_exteriorDerivative_codifferential_eq_zero g o α β
  have hce : metricFormL2Inner g (metricCodifferentialThreeForm g o β)
      (exteriorDerivative α) = 0 := by
    rw [metricFormL2Inner_symm, hec]
  simp only [metricFormL2Inner_add_left, metricFormL2Inner_add_right,
    he, he', hc, hc', hec, hce, add_zero, zero_add]

/-- A vanishing sum of harmonic, exact and coexact smooth two-forms has all
three summands zero. The potentials need not themselves vanish. -/
theorem harmonic_exact_coexact_twoForm_sum_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (h : DifferentialForm I M 2) (hh : metricHodgeLaplacianTwoForm g o h = 0)
    (α : DifferentialForm I M 1) (β : DifferentialForm I M 3) :
    h + exteriorDerivative α + metricCodifferentialThreeForm g o β = 0 ↔
      And (h = 0) (And (exteriorDerivative α = 0) (metricCodifferentialThreeForm g o β = 0)) := by
  constructor
  · intro hs
    have he := harmonic_exact_coexact_twoForm_normSq g o h hh α β
    rw [hs, metricFormL2Inner_zero_left] at he
    have h₁ := metricFormL2Inner_self_nonneg g h
    have h₂ := metricFormL2Inner_self_nonneg g (exteriorDerivative α)
    have h₃ := metricFormL2Inner_self_nonneg g (metricCodifferentialThreeForm g o β)
    exact ⟨(metricFormL2Inner_self_eq_zero g h).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith)⟩
  · rintro ⟨rfl, hα, hβ⟩
    rw [hα, hβ, zero_add, zero_add]

/-- The harmonic, exact and coexact summands of any smooth decomposition are
unique, although their one-form and three-form potentials need not be. -/
theorem harmonic_exact_coexact_twoForm_unique
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (h₁ h₂ : DifferentialForm I M 2)
    (hh₁ : metricHodgeLaplacianTwoForm g o h₁ = 0)
    (hh₂ : metricHodgeLaplacianTwoForm g o h₂ = 0)
    (α₁ α₂ : DifferentialForm I M 1) (β₁ β₂ : DifferentialForm I M 3)
    (hs : h₁ + exteriorDerivative α₁ + metricCodifferentialThreeForm g o β₁ =
      h₂ + exteriorDerivative α₂ + metricCodifferentialThreeForm g o β₂) :
    And (h₁ = h₂) (And (exteriorDerivative α₁ = exteriorDerivative α₂)
      (metricCodifferentialThreeForm g o β₁ = metricCodifferentialThreeForm g o β₂)) := by
  have hh : metricHodgeLaplacianTwoForm g o (h₁ - h₂) = 0 := by
    rw [map_sub, hh₁, hh₂, sub_self]
  have hd : exteriorDerivative (α₁ - α₂) =
      exteriorDerivative α₁ - exteriorDerivative α₂ :=
    (exteriorDerivativeLinearMap 1).map_sub α₁ α₂
  have hz : (h₁ - h₂) + exteriorDerivative (α₁ - α₂) +
      metricCodifferentialThreeForm g o (β₁ - β₂) = 0 := by
    rw [hd, map_sub]
    calc
      _ = (h₁ + exteriorDerivative α₁ + metricCodifferentialThreeForm g o β₁) -
        (h₂ + exteriorDerivative α₂ + metricCodifferentialThreeForm g o β₂) := by abel
      _ = 0 := sub_eq_zero.mpr hs
  have h := (harmonic_exact_coexact_twoForm_sum_eq_zero_iff g o (h₁ - h₂) hh
    (α₁ - α₂) (β₁ - β₂)).mp hz
  rw [hd, map_sub] at h
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2.1, sub_eq_zero.mp h.2.2⟩

end IndexTheory
