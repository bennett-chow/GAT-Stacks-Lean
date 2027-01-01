import IndexTheory.Integration.TopFormDensity

/-! # Algebra and orientation of scalar top-form densities -/

open scoped Manifold ContDiff
open DifferentialGeometry

noncomputable section

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Nontrivial E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n)

@[simp]
theorem topFormDensity_zero (x : M) :
    topFormDensity g o (0 : DifferentialForm I M n) x = 0 := by
  exact congrFun (topFormDensity_unique g o 0 (fun _ => 0) (by simp)) x

@[simp]
theorem topFormDensity_add (α β : DifferentialForm I M n) (x : M) :
    topFormDensity g o (α + β) x =
      topFormDensity g o α x + topFormDensity g o β x := by
  apply congrFun (topFormDensity_unique g o (α + β) _ _) x
  intro y
  rw [DifferentialForm.add_apply, eq_topFormDensity_smul g o α y,
    eq_topFormDensity_smul g o β y, add_smul]

@[simp]
theorem topFormDensity_smul (r : ℝ) (α : DifferentialForm I M n) (x : M) :
    topFormDensity g o (r • α) x = r * topFormDensity g o α x := by
  apply congrFun (topFormDensity_unique g o (r • α) _ _) x
  intro y
  rw [DifferentialForm.smul_apply, eq_topFormDensity_smul g o α y, smul_smul]

@[simp]
theorem topFormDensity_neg (α : DifferentialForm I M n) (x : M) :
    topFormDensity g o (-α) x = -topFormDensity g o α x := by
  rw [← neg_one_smul ℝ α, topFormDensity_smul, neg_one_mul]

@[simp]
theorem topFormDensity_opposite (α : DifferentialForm I M n) (x : M) :
    topFormDensity g o.opposite α x = -topFormDensity g o α x := by
  apply congrFun (topFormDensity_unique g o.opposite α _ _) x
  intro y
  rw [metricVolumeFormAt_opposite, neg_smul_neg, ← eq_topFormDensity_smul]

end IndexTheory
