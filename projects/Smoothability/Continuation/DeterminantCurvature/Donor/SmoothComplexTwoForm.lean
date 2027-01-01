/- Selected original source.
Provenance: work/determinant-curvature-port/Forms/source-provenance.json. -/
module

public import Continuation.DeterminantCurvature.Tensor.Alternating.BundleDefs
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Complex.Basic

/-! # The original smooth complex two-form section carrier -/

@[expose] public section

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace IndexTheory.Index.MetricComplexTwoForm4
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original actual determinant-curvature two-form section carrier. -/
abbrev SmoothComplexTwoForm := ContMDiffSection I (R4 [⋀^Fin 2]→L[ℝ] ℂ) ∞
  (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℂ (Bundle.Trivial M ℂ))

end IndexTheory.Index.MetricComplexTwoForm4
