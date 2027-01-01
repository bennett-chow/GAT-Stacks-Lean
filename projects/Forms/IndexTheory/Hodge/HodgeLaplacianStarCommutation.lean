import IndexTheory.Hodge.HarmonicHodgeStar

/-! # Hodge star commutes with the actual nonnegative Hodge Laplacian

The proof uses the endpoint-safe bilinear energy, so zero and top degrees do
not require a fictitious negative-degree form space or truncated subtraction.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [I.Boundaryless]

/-- The codifferential energy equals the exterior-derivative energy of the
actual complementary star; its convention sign cancels in the pairing. -/
theorem metricCodifferential_pairing_hodgeStar
    {n k l : ℕ} (hkl : (k+1)+l=n) (hlk : (l+1)+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α β : DifferentialForm I M (k+1)) :
    metricFormL2Inner g (metricCodifferential g k α) (metricCodifferential g k β) =
      metricFormL2Inner g
        (DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o α))
        (DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o β)) := by
  rw [metricCodifferential_eq_hodgeStar_exteriorDerivative_hodgeStar hkl hlk g o α,
    metricCodifferential_eq_hodgeStar_exteriorDerivative_hodgeStar hkl hlk g o β,
    metricFormL2Inner_smul_left, metricFormL2Inner_smul_right,
    metricFormL2Inner_metricHodgeStar, ← mul_assoc, ← mul_pow]
  norm_num

/-- In every degree, including degree zero, the Hodge bilinear energy is the
sum of the `d` energy of the form and the `d` energy of its Hodge star. -/
theorem metricHodgeLaplacian_pairing_hodgeStar {n k l : ℕ} (hkl : k+l=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (metricHodgeLaplacian g k α) β =
      metricFormL2Inner g (DifferentialForm.exteriorDerivative α)
        (DifferentialForm.exteriorDerivative β) +
      metricFormL2Inner g
        (DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o α))
        (DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o β)) := by
  cases k with
  | zero =>
    have ht : DifferentialForm.exteriorDerivative (metricHodgeStar hkl g o α) = 0 :=
      DifferentialForm.exteriorDerivative_eq_zero_of_finrank _ (by have := o.dimension_eq; omega)
    rw [metricHodgeLaplacian_zero_pairing, ht, metricFormL2Inner_zero_left, add_zero]
  | succ k =>
    rw [metricHodgeLaplacian_succ_pairing,
      metricCodifferential_pairing_hodgeStar hkl (by omega)]
    exact add_comm _ _

/-- The Hodge energy is unchanged when both arguments are carried to the
complementary degree by the actual star. -/
theorem metricHodgeLaplacian_hodgeStar_pairing {n k l : ℕ}
    (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α β : DifferentialForm I M k) :
    metricFormL2Inner g (metricHodgeLaplacian g l (metricHodgeStar hkl g o α))
      (metricHodgeStar hkl g o β) = metricFormL2Inner g (metricHodgeLaplacian g k α) β := by
  rw [metricHodgeLaplacian_pairing_hodgeStar hlk,
    metricHodgeStar_sq hkl hlk, metricHodgeStar_sq hkl hlk,
    DifferentialForm.exteriorDerivative_smul, DifferentialForm.exteriorDerivative_smul,
    metricFormL2Inner_smul_left, metricFormL2Inner_smul_right,
    ← mul_assoc, ← mul_pow]
  norm_num only [neg_mul_neg, one_mul, one_pow]
  rw [metricHodgeLaplacian_pairing_hodgeStar hkl]
  exact add_comm _ _

omit [I.Boundaryless] in
private theorem form_pairing_left_ext (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α β : DifferentialForm I M k)
    (h : ∀ γ, metricFormL2Inner g α γ = metricFormL2Inner g β γ) : α = β := by
  apply sub_eq_zero.mp
  apply (metricFormL2Inner_self_eq_zero g _).mp
  have he := h (α-β)
  have ha : metricFormL2Inner g (α-β) (α-β) + metricFormL2Inner g β (α-β) =
      metricFormL2Inner g α (α-β) := by
    rw [← metricFormL2Inner_add_left, sub_add_cancel]
  linarith

/-- The actual nonnegative Hodge Laplacian commutes with the actual smooth
star in arbitrary complementary degrees, including both degree endpoints. -/
theorem metricHodgeLaplacian_hodgeStar {n k l : ℕ}
    (hkl : k+l=n) (hlk : l+k=n)
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)
    (α : DifferentialForm I M k) :
    metricHodgeLaplacian g l (metricHodgeStar hkl g o α) =
      metricHodgeStar hkl g o (metricHodgeLaplacian g k α) := by
  apply form_pairing_left_ext g
  intro β
  obtain ⟨γ, rfl⟩ := (metricHodgeStarEquiv hkl hlk g o).surjective β
  change metricFormL2Inner g (metricHodgeLaplacian g l (metricHodgeStar hkl g o α))
    (metricHodgeStar hkl g o γ) = _
  rw [metricHodgeLaplacian_hodgeStar_pairing hkl hlk,
    metricHodgeStarEquiv_apply, metricFormL2Inner_metricHodgeStar]

end IndexTheory
