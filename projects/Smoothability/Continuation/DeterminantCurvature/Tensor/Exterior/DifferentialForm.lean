/- Selected original source.
Provenance: work/determinant-curvature-port/Forms/source-provenance.json. -/
module

public import Continuation.DeterminantCurvature.Tensor.Alternating.BundleDefs
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-! # The original smooth real differential-form carrier -/

@[expose] public section

noncomputable section
open Bundle
open scoped Topology Manifold ContDiff Bundle

namespace DifferentialGeometry

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM)
  (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]

abbrev DifferentialForm (k : ℕ) :=
  ContMDiffSection IM (EM [⋀^Fin k]→L[ℝ] ℝ) ∞
    (Bundle.continuousAlternatingMap ℝ (Fin k) EM (TangentSpace IM) ℝ (Bundle.Trivial M ℝ))

end DifferentialGeometry
