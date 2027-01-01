import Continuation.SignatureTensorFibers.TensorFibers

/-! The original tensor model maps preserve their original fiber norms. -/

noncomputable section

open scoped Manifold

namespace DifferentialGeometry.Tensor0SBundle
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- The original covariant tensor model equivalence preserves its original operator norm. -/
theorem tensor0SSpaceContinuousLinearEquiv_isometry (s : ℕ) (x : M) :
    Isometry (tensor0SSpaceContinuousLinearEquiv (I := I) s x) := by
  apply isometry_iff_dist_eq.mpr
  intro A B
  rfl

/-- The original mixed tensor model equivalence preserves its induced operator norm. -/
theorem tensorRSSpaceContinuousLinearEquiv_isometry (r s : ℕ) (x : M) :
    Isometry (tensorRSSpaceContinuousLinearEquiv (I := I) r s x) := by
  apply isometry_iff_dist_eq.mpr
  intro A B
  rfl

end DifferentialGeometry.Tensor0SBundle
