import Continuation.DeterminantComparison.Tensor.Exterior.Cochain
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-! # Classes of closed forms in the existing de Rham cohomology -/
noncomputable section
open Manifold DifferentialGeometry CategoryTheory
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

/-- The cohomology class of an actual closed smooth form in the existing de Rham complex. -/
def closedFormToDeRham (k : ℕ) :
    (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker →ₗ[ℝ]
      deRhamCohomology (IM := I) (M := M) k := by
  let C := deRhamCochainComplex (IM := I) (M := M)
  let incl : ModuleCat.of ℝ (exteriorDerivativeLinearMap (IM := I) (M := M) k).ker ⟶
      C.X k := ModuleCat.ofHom (exteriorDerivativeLinearMap k).ker.subtype
  have hi : incl ≫ C.d k (k + 1) = 0 := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro α
    change C.d k (k + 1) (α : DifferentialForm I M k) = 0
    rw [deRhamCochainComplex_d]
    exact α.property
  exact ((C.liftCycles incl (k + 1) (by simp) hi) ≫ C.homologyπ k).hom

end DifferentialGeometry.DifferentialForm
