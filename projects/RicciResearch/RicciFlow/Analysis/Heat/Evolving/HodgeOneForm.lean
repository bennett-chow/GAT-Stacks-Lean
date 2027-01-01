/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.OneFormSolution
import RicciFlow.Geometry.Hodge.Codifferential

/-!
# The exterior Hodge equation for the existing one-form heat solutions

The rough-minus-Ricci solution predicate agrees with the exterior Hodge
equation after the canonical conversion from covariant tensors to forms.
This connects the norm, uniqueness, gauge and exact-data results to the
operator used in the manuscript.
-/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.DifferentialForm DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Geometry.Hodge RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M]

private local instance : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private local instance : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

/-- Every classical solution of the existing one-form equation satisfies
the equation with the actual exterior Hodge Laplacian. -/
theorem IsOneFormHeatSolution.hodge_equation
    {g : ℝ → SmoothRiemannianMetric I M} {s t : ℝ}
    {alpha : ℝ → Tensor0SField (I := I) (M := M) ∞ 1}
    (ha : IsOneFormHeatSolution g s t alpha)
    {r : ℝ} (hr : r ∈ Set.Ioo s t) (x : M) (v : TangentSpace I x) :
    HasDerivAt (fun q => alpha q x (fun _ : Fin 1 => v))
      ((AlternatingSection.toMultilinearSection
        (F := E) (E := (TangentSpace I : M → Type _))
          (hodgeLaplacianOne (g r)
            (ofCotangent (fun y => cotangentToCLM (alpha r y))
              (cotangentToCLM_contMDiff (alpha r))))) x (fun _ : Fin 1 => v)) r := by
  rw [hodgeLaplacianOne_eq_rough_sub_ricci, toMultilinear_ofCotangent_cotangentToCLM]
  exact ha.equation r hr x v

end RicciFlow.Analysis.Heat.Evolving
