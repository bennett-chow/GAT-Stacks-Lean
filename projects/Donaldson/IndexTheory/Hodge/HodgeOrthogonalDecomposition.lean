import IndexTheory.Hodge.HodgeEnergy

/-! # Orthogonality and uniqueness of the smooth positive-degree form Hodge summands -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
  [I.Boundaryless]

/-- Harmonic, exact and coexact smooth positive-degree forms satisfy the geometric
Pythagorean identity. Existence of such a decomposition is a separate theorem. -/
theorem harmonic_exact_coexact_form_normSq
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : DifferentialForm I M (k + 1)) (hh : metricHodgeLaplacian g (k + 1) h = 0)
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1)) :
    metricFormL2Inner g (h + exteriorDerivative α + metricCodifferential g (k + 1) β)
      (h + exteriorDerivative α + metricCodifferential g (k + 1) β) =
    metricFormL2Inner g h h +
      metricFormL2Inner g (exteriorDerivative α) (exteriorDerivative α) +
      metricFormL2Inner g (metricCodifferential g (k + 1) β)
        (metricCodifferential g (k + 1) β) := by
  have hz := (metricHodgeLaplacian_succ_eq_zero_iff g k h).mp hh
  have he : metricFormL2Inner g (exteriorDerivative α) h = 0 := by
    rw [metricFormL2Inner_exteriorDerivative, hz.2, metricFormL2Inner_zero_right]
  have he' : metricFormL2Inner g h (exteriorDerivative α) = 0 := by
    rw [metricFormL2Inner_symm, he]
  have hc : metricFormL2Inner g h (metricCodifferential g (k + 1) β) = 0 := by
    rw [← metricFormL2Inner_exteriorDerivative, hz.1, metricFormL2Inner_zero_left]
  have hc' : metricFormL2Inner g (metricCodifferential g (k + 1) β) h = 0 := by
    rw [metricFormL2Inner_symm, hc]
  have hec := metricFormL2Inner_exteriorDerivative_metricCodifferential_eq_zero g k α β
  have hce : metricFormL2Inner g (metricCodifferential g (k + 1) β)
      (exteriorDerivative α) = 0 := by
    rw [metricFormL2Inner_symm, hec]
  simp only [metricFormL2Inner_add_left, metricFormL2Inner_add_right,
    he, he', hc, hc', hec, hce, add_zero, zero_add]

/-- A vanishing sum of harmonic, exact and coexact smooth positive-degree forms has all
three summands zero. The potentials need not themselves vanish. -/
theorem harmonic_exact_coexact_form_sum_eq_zero_iff
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h : DifferentialForm I M (k + 1)) (hh : metricHodgeLaplacian g (k + 1) h = 0)
    (α : DifferentialForm I M k) (β : DifferentialForm I M (k + 1 + 1)) :
    h + exteriorDerivative α + metricCodifferential g (k + 1) β = 0 ↔
      And (h = 0) (And (exteriorDerivative α = 0) (metricCodifferential g (k + 1) β = 0)) := by
  constructor
  · intro hs
    have he := harmonic_exact_coexact_form_normSq g k h hh α β
    rw [hs, metricFormL2Inner_zero_left] at he
    have h₁ := metricFormL2Inner_self_nonneg g h
    have h₂ := metricFormL2Inner_self_nonneg g (exteriorDerivative α)
    have h₃ := metricFormL2Inner_self_nonneg g (metricCodifferential g (k + 1) β)
    exact ⟨(metricFormL2Inner_self_eq_zero g h).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith),
      (metricFormL2Inner_self_eq_zero g _).mp (by linarith)⟩
  · rintro ⟨rfl, hα, hβ⟩
    rw [hα, hβ, zero_add, zero_add]

/-- The harmonic, exact and coexact summands of any smooth decomposition are
unique, although their potentials need not be. -/
theorem harmonic_exact_coexact_form_unique
    (g : SmoothRiemannianMetric I M) (k : ℕ)
    (h₁ h₂ : DifferentialForm I M (k + 1))
    (hh₁ : metricHodgeLaplacian g (k + 1) h₁ = 0)
    (hh₂ : metricHodgeLaplacian g (k + 1) h₂ = 0)
    (α₁ α₂ : DifferentialForm I M k) (β₁ β₂ : DifferentialForm I M (k + 1 + 1))
    (hs : h₁ + exteriorDerivative α₁ + metricCodifferential g (k + 1) β₁ =
      h₂ + exteriorDerivative α₂ + metricCodifferential g (k + 1) β₂) :
    And (h₁ = h₂) (And (exteriorDerivative α₁ = exteriorDerivative α₂)
      (metricCodifferential g (k + 1) β₁ = metricCodifferential g (k + 1) β₂)) := by
  have hh : metricHodgeLaplacian g (k + 1) (h₁ - h₂) = 0 := by
    rw [map_sub, hh₁, hh₂, sub_self]
  have hd : exteriorDerivative (α₁ - α₂) =
      exteriorDerivative α₁ - exteriorDerivative α₂ :=
    (exteriorDerivativeLinearMap k).map_sub α₁ α₂
  have hz : (h₁ - h₂) + exteriorDerivative (α₁ - α₂) +
      metricCodifferential g (k + 1) (β₁ - β₂) = 0 := by
    rw [hd, map_sub]
    calc
      _ = (h₁ + exteriorDerivative α₁ + metricCodifferential g (k + 1) β₁) -
        (h₂ + exteriorDerivative α₂ + metricCodifferential g (k + 1) β₂) := by abel
      _ = 0 := sub_eq_zero.mpr hs
  have h := (harmonic_exact_coexact_form_sum_eq_zero_iff g k (h₁ - h₂) hh
    (α₁ - α₂) (β₁ - β₂)).mp hz
  rw [hd, map_sub] at h
  exact ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2.1, sub_eq_zero.mp h.2.2⟩

/-- In degree zero there are just harmonic and coexact orthogonal components. -/
theorem harmonic_coexact_zeroForm_normSq
    (g : SmoothRiemannianMetric I M) (h : DifferentialForm I M 0)
    (hh : metricHodgeLaplacian g 0 h = 0) (β : DifferentialForm I M 1) :
    metricFormL2Inner g (h + metricCodifferential g 0 β) (h + metricCodifferential g 0 β) =
      metricFormL2Inner g h h +
        metricFormL2Inner g (metricCodifferential g 0 β) (metricCodifferential g 0 β) := by
  have hz := (metricHodgeLaplacian_zero_eq_zero_iff g h).mp hh
  have hc : metricFormL2Inner g h (metricCodifferential g 0 β) = 0 := by
    rw [← metricFormL2Inner_exteriorDerivative, hz, metricFormL2Inner_zero_left]
  have hc' : metricFormL2Inner g (metricCodifferential g 0 β) h = 0 := by
    rw [metricFormL2Inner_symm, hc]
  simp only [metricFormL2Inner_add_left, metricFormL2Inner_add_right, hc, hc', add_zero, zero_add]

/-- The harmonic and coexact degree-zero components are unique; their potentials need not be. -/
theorem harmonic_coexact_zeroForm_unique
    (g : SmoothRiemannianMetric I M) (h₁ h₂ : DifferentialForm I M 0)
    (hh₁ : metricHodgeLaplacian g 0 h₁ = 0) (hh₂ : metricHodgeLaplacian g 0 h₂ = 0)
    (β₁ β₂ : DifferentialForm I M 1)
    (hs : h₁ + metricCodifferential g 0 β₁ = h₂ + metricCodifferential g 0 β₂) :
    And (h₁ = h₂) (metricCodifferential g 0 β₁ = metricCodifferential g 0 β₂) := by
  have hh : metricHodgeLaplacian g 0 (h₁ - h₂) = 0 := by
    rw [map_sub, hh₁, hh₂, sub_self]
  have hz : (h₁ - h₂) + metricCodifferential g 0 (β₁ - β₂) = 0 := by
    rw [map_sub]
    calc
      _ = (h₁ + metricCodifferential g 0 β₁) - (h₂ + metricCodifferential g 0 β₂) := by abel
      _ = 0 := sub_eq_zero.mpr hs
  have he := harmonic_coexact_zeroForm_normSq g (h₁ - h₂) hh (β₁ - β₂)
  rw [hz, metricFormL2Inner_zero_left] at he
  have hh0 := metricFormL2Inner_self_nonneg g (h₁ - h₂)
  have hδ0 := metricFormL2Inner_self_nonneg g (metricCodifferential g 0 (β₁ - β₂))
  have hh' : h₁ - h₂ = 0 := (metricFormL2Inner_self_eq_zero g _).mp (by linarith)
  have hδ' : metricCodifferential g 0 (β₁ - β₂) = 0 :=
    (metricFormL2Inner_self_eq_zero g _).mp (by linarith)
  rw [map_sub] at hδ'
  exact ⟨sub_eq_zero.mp hh', sub_eq_zero.mp hδ'⟩

end IndexTheory
