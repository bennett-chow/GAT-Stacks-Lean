import Continuation.SignatureTensorMetrics.OrthonormalCoordinates
import Continuation.SignatureHodgeAlgebra.MusicalEquivalence

/-! Exact factorial comparison of the original tensor metric with the canonical exterior metric. -/

noncomputable section
open Bundle
open scoped Manifold ContDiff RealInnerProductSpace
namespace DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- On alternating tensors the original ordered tensor metric is `k!` times the canonical
exterior metric, with the actual musical equivalence of the given tangent metric. -/
theorem inner0S_alternating_eq_factorial_mul_inner (g : SmoothRiemannianMetric I M)
    (x : M) (k : ℕ) (a b : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner0S g x k a.toContinuousMultilinearMap b.toContinuousMultilinearMap =
      (k.factorial : ℝ) *
        ⟪(exteriorPower.musicalEquiv k).symm a, (exteriorPower.musicalEquiv k).symm b⟫ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let e := stdOrthonormalBasis ℝ (TangentSpace I x)
  have he : ∀ i j, g.inner x (e i) (e j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp e.orthonormal
  exact (inner0S_eq_sum_orthonormalBasis g x k e.toBasis he
    a.toContinuousMultilinearMap b.toContinuousMultilinearMap).trans
      (exteriorPower.sum_mul_eq_factorial_mul_inner k e a b)

/-- In degree two the original tensor metric carries the factor two. -/
theorem inner0S_two_alternating_eq_two_mul_inner (g : SmoothRiemannianMetric I M)
    (x : M) (a b : TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    inner0S g x 2 a.toContinuousMultilinearMap b.toContinuousMultilinearMap =
      2 * ⟪(exteriorPower.musicalEquiv 2).symm a, (exteriorPower.musicalEquiv 2).symm b⟫ := by
  simpa only [Nat.factorial_two, Nat.cast_ofNat] using
    inner0S_alternating_eq_factorial_mul_inner g x 2 a b

/-- The original alternating tensor's squared norm has the same factorial normalization. -/
theorem normSq0S_alternating_eq_factorial_mul_norm_sq (g : SmoothRiemannianMetric I M)
    (x : M) (k : ℕ) (a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    normSq0S g x k a.toContinuousMultilinearMap =
      (k.factorial : ℝ) * ‖(exteriorPower.musicalEquiv k).symm a‖ ^ 2 := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  exact (inner0S_alternating_eq_factorial_mul_inner g x k a a).trans
    (congrArg ((k.factorial : ℝ) * ·) (real_inner_self_eq_norm_sq _))

end DifferentialGeometry.Tensor0SBundle
