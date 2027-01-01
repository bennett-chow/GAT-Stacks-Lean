import Continuation.SignatureDeRhamComplex.Pullback
import Continuation.SignatureDeRhamComplex.Representatives

/-! Pullback of an original closed representative and the zero class in degree zero. -/
noncomputable section

open Bundle Set Function Filter TopologicalSpace CategoryTheory
open DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Topology Manifold ContDiff Bundle

namespace IndexTheory.DeRham

universe u v w

attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  [BoundarylessManifold I N]

/-- In degree zero, a closed form with zero de Rham class is zero. -/
theorem closedFormToDeRham_zero_eq_zero'
    (α : (exteriorDerivativeLinearMap (IM := I) (M := N) 0).ker)
    (h : closedFormToDeRham 0 α = 0) : (α : DifferentialForm I N 0) = 0 := by
  let C := deRhamCochainComplex (IM := I) (M := N)
  have h' : closedFormToDeRham 0 α = closedFormToDeRham 0 0 := by
    rw [h, LinearMap.map_zero]
  have h1 : (C.pOpcycles 0).hom (α : DifferentialForm I N 0) =
      (C.pOpcycles 0).hom ((0 : (exteriorDerivativeLinearMap (IM := I) (M := N) 0).ker) :
        DifferentialForm I N 0) := by
    rw [← djClosedFormToDeRham_homologyι, ← djClosedFormToDeRham_homologyι, h']
  have h2 := (ShortComplex.moduleCat_pOpcycles_eq_iff (C.sc 0) _ _).1 h1
  change (α : DifferentialForm I N 0) - _ ∈
    (C.d ((ComplexShape.up ℕ).prev 0) 0).hom.range at h2
  rw [CochainComplex.prev_nat_zero, C.shape 0 0 (by simp), ModuleCat.hom_zero,
    LinearMap.range_zero] at h2
  have h3 : (α : DifferentialForm I N 0) -
      ((0 : (exteriorDerivativeLinearMap (IM := I) (M := N) 0).ker) :
        DifferentialForm I N 0) = 0 := h2
  rw [ZeroMemClass.coe_zero, sub_zero] at h3
  exact h3

variable {E' : Type u} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type v} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N' : Type w} [TopologicalSpace N'] [ChartedSpace H' N'] [IsManifold I' ∞ N']
  [BoundarylessManifold I' N']

theorem pullback_mem_ker_exteriorDerivative (g : N → N') (hg : ContMDiff I I' ∞ g) {k : ℕ}
    (α : (exteriorDerivativeLinearMap (IM := I') (M := N') k).ker) :
    pullback g hg (α : DifferentialForm I' N' k) ∈
      (exteriorDerivativeLinearMap (IM := I) (M := N) k).ker := by
  rw [LinearMap.mem_ker]
  change exteriorDerivative (pullback g hg (α : DifferentialForm I' N' k)) = 0
  rw [← exteriorDerivative_pullback]
  have hα : exteriorDerivative (α : DifferentialForm I' N' k) = 0 := α.property
  rw [hα]
  exact map_zero (pullbackLinearMap g hg (k + 1))

/-- Pullback in de Rham cohomology is computed on closed representatives. -/
theorem djPullbackCohomologyMap_closedFormToDeRham (g : N → N') (hg : ContMDiff I I' ∞ g)
    (k : ℕ) (α : (exteriorDerivativeLinearMap (IM := I') (M := N') k).ker) :
    (pullbackCohomologyMap g hg k).hom (closedFormToDeRham k α) =
      closedFormToDeRham k ⟨pullback g hg (α : DifferentialForm I' N' k),
        pullback_mem_ker_exteriorDerivative g hg α⟩ := by
  exact homologyMap_eq_of_representatives (pullbackCochainMap g hg) k
    (djClosedFormToDeRham_homologyι k α)
    (djClosedFormToDeRham_homologyι k
      ⟨pullback g hg (α : DifferentialForm I' N' k), pullback_mem_ker_exteriorDerivative g hg α⟩)

end IndexTheory.DeRham
