/- Selected original source.
Provenance: work/determinant-curvature-port/Forms/source-provenance.json. -/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Geometry.Manifold.VectorBundle.Hom
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # The original smooth real cotangent section carrier -/

@[expose] public section

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace IndexTheory.Index.Spin4.VariationWeitzenbock4
local notation "E4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A genuine smooth real cotangent section on the original tangent bundle. -/
abbrev SmoothRealOneForm := ContMDiffSection I (E4 →L[ℝ] ℝ) ∞
  (fun x : M => TangentSpace I x →L[ℝ] Bundle.Trivial M ℝ x)

end IndexTheory.Index.Spin4.VariationWeitzenbock4
