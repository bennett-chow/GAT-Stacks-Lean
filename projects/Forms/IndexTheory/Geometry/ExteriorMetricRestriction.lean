import IndexTheory.Geometry.MetricFormPairing
import DifferentialGeometry.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype

/-! # Exterior metrics on open submanifolds -/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Restricting the Riemannian metric to an open submanifold preserves every exterior
inner product under the canonical identification of tangent spaces. -/
theorem metricExteriorInnerAt_restrictOpen (g : SmoothRiemannianMetric I M) (U : Opens M)
    (x : U) {k : ℕ} (α β : TangentSpace I (x : M) [⋀^Fin k]→L[ℝ] ℝ) :
    metricExteriorInnerAt (g.restrictOpen U) x α β = metricExteriorInnerAt g x α β := by
  obtain ⟨b, hb⟩ := exists_orthonormal_basis g (x : M)
  have hbU : ∀ i j, (g.restrictOpen U).inner x (b i) (b j) = if i = j then 1 else 0 := by
    intro i j
    exact hb i j
  have hk : (k.factorial : ℝ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have h1 := factorial_mul_metricExteriorInnerAt (g.restrictOpen U) x b hbU α β
  have h2 := factorial_mul_metricExteriorInnerAt g (x : M) b hb α β
  exact mul_left_cancel₀ hk (h1.trans h2.symm)

end IndexTheory

end
