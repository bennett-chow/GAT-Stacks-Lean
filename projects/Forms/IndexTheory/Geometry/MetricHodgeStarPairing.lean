import IndexTheory.Geometry.SmoothHodgeStar
import IndexTheory.Integration.MetricFormL2Pairing

/-! # Smooth Hodge star equivalence and its integrated metric laws -/
noncomputable section
set_option autoImplicit false
open Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The smooth Hodge star is an equivalence, with inverse the signed complementary star. -/
def metricHodgeStarEquiv {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) :
    DifferentialForm I M k ≃ₗ[ℝ] DifferentialForm I M l where
  toLinearMap := metricHodgeStar hkl g o
  invFun β := (-1 : ℝ)^(k*l) • metricHodgeStar hlk g o β
  left_inv α := by
    change (-1 : ℝ)^(k*l) • metricHodgeStar hlk g o (metricHodgeStar hkl g o α) = α
    rw [metricHodgeStar_sq, smul_smul, ← mul_pow]
    simp
  right_inv β := by
    change metricHodgeStar hkl g o ((-1 : ℝ)^(k*l) • metricHodgeStar hlk g o β) = β
    rw [map_smul, metricHodgeStar_sq, Nat.mul_comm l k, smul_smul, ← mul_pow]
    simp

/-- The forward equivalence is the actual smooth metric Hodge star. -/
theorem metricHodgeStarEquiv_apply {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    metricHodgeStarEquiv hkl hlk g o α = metricHodgeStar hkl g o α := rfl

/-- The inverse equivalence is the reverse Hodge star with the square sign. -/
theorem metricHodgeStarEquiv_symm_apply {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (β : DifferentialForm I M l) :
    (metricHodgeStarEquiv hkl hlk g o).symm β =
      (-1 : ℝ)^(k*l) • metricHodgeStar hlk g o β := rfl

section
variable [T2Space M] [SigmaCompactSpace M]

/-- The Hodge star preserves the actual integrated exterior metric pairing. -/
theorem metricFormL2Inner_metricHodgeStar {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (metricHodgeStar hkl g o α) (metricHodgeStar hkl g o β) =
      metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_metricHodgeStar]

/-- The adjoint of Hodge star is the signed complementary Hodge star. -/
theorem metricFormL2Inner_hodgeStar_left {n k l : ℕ} (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    metricFormL2Inner g (metricHodgeStar hkl g o α) β =
      (-1 : ℝ)^(k*l) * metricFormL2Inner g α (metricHodgeStar hlk g o β) := by
  have h := metricFormL2Inner_metricHodgeStar hkl g o α
    ((metricHodgeStarEquiv hkl hlk g o).symm β)
  change metricFormL2Inner g (metricHodgeStar hkl g o α)
    (metricHodgeStarEquiv hkl hlk g o ((metricHodgeStarEquiv hkl hlk g o).symm β)) = _ at h
  rw [LinearEquiv.apply_symm_apply, metricHodgeStarEquiv_symm_apply,
    metricFormL2Inner_smul_right] at h
  exact h

end
end IndexTheory
