import Continuation.SignatureExteriorEnergy.WedgeMetric

/-! # Cauchy–Schwarz for the canonical exterior metric -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff InnerProductSpace RealInnerProductSpace

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pointwise exterior pairing satisfies Cauchy–Schwarz in every degree. -/
theorem metricExteriorInnerAt_sq_le {k : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (α β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) :
    (metricExteriorInnerAt g x α β) ^ 2 ≤
      metricExteriorInnerAt g x α α * metricExteriorInnerAt g x β β := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  unfold metricExteriorInnerAt
  simpa only [pow_two] using real_inner_mul_inner_self_le
    ((exteriorPower.musicalEquiv k).symm α) ((exteriorPower.musicalEquiv k).symm β)

/-- Inserting Hodge star in the quadratic two-form density does not increase
its absolute value beyond the positive metric norm density. -/
theorem abs_metricExteriorInnerAt_hodgeStarTwoForm_le
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (α : DifferentialForm I M 2) (x : M) :
    |metricExteriorInnerAt g x (metricHodgeStarTwoForm g o α x) (α x)| ≤
      metricExteriorInnerAt g x (α x) (α x) := by
  have h := metricExteriorInnerAt_sq_le g x (metricHodgeStarTwoForm g o α x) (α x)
  rw [metricExteriorInnerAt_hodgeStarTwoForm, ← pow_two] at h
  exact (sq_le_sq₀ (abs_nonneg _) (metricExteriorInnerAt_self_nonneg g x (α x))).mp
    (by simpa only [sq_abs] using h)

end IndexTheory
