import IndexTheory.Topology.BoundaryModel
import IndexTheory.Topology.BoundaryFrontierHomeomorph
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
import DifferentialGeometry.Geometry.Boundary.SmoothFactorization

/-! # Smooth identification of coincident boundary pieces -/
noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary
namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  {n m : ℕ} [NeZero n] [NeZero m] {K L : Set M}

/-- If the frontier of one closed smooth domain is an open piece of the
frontier of another, the identity on ambient points is a diffeomorphism of
these boundary manifolds. No smoothness of this identification is assumed. -/
def boundaryDiffeomorphOfFrontierSubset
    (C : SmoothBoundaryAtlas I n K) (D : SmoothBoundaryAtlas I m L)
    (hK : IsClosed K) (hL : IsClosed L) (hsub : frontier K ⊆ frontier L) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    (U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ m) L)) →
    (∀ x : BoundaryManifold (𝓡∂ m) L, x ∈ U ↔ x.val.val ∈ frontier K) →
    BoundaryManifold (𝓡∂ n) K ≃ₘ⟮HasSmoothBoundary.boundaryModel (𝓡∂ n),
      HasSmoothBoundary.boundaryModel (𝓡∂ m)⟯ U := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro U hU
  let eC := C.boundaryFrontierHomeomorph hK
  let eD := D.boundaryFrontierHomeomorph hL
  refine {
    toFun := fun x => ⟨eD.symm ⟨x.val.val,hsub (eC x).property⟩,
      (hU _).mpr (eC x).property⟩
    invFun := fun x => eC.symm ⟨x.val.val.val,(hU x.val).mp x.property⟩
    left_inv := fun x => by apply Subtype.ext; rfl
    right_inv := fun x => by apply Subtype.ext; apply Subtype.ext; rfl
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply (ContMDiff.subtypeVal_comp_iff U _).mp
    apply contMDiff_boundaryInclusion_comp_iff.mp
    apply (D.contMDiff_iff_subtype_val _).mpr
    exact C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff
  · apply contMDiff_boundaryInclusion_comp_iff.mp
    apply (C.contMDiff_iff_subtype_val _).mpr
    exact D.contMDiff_subtype_val.comp
      (boundaryInclusion_contMDiff.comp _root_.contMDiff_subtype_val)

@[simp]
theorem boundaryDiffeomorphOfFrontierSubset_apply_val
    (C : SmoothBoundaryAtlas I n K) (D : SmoothBoundaryAtlas I m L)
    (hK : IsClosed K) (hL : IsClosed L) (hsub : frontier K ⊆ frontier L) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ m) L))
      (hU : ∀ x : BoundaryManifold (𝓡∂ m) L, x ∈ U ↔ x.val.val ∈ frontier K)
      (x : BoundaryManifold (𝓡∂ n) K),
      (C.boundaryDiffeomorphOfFrontierSubset D hK hL hsub U hU x).val.val.val = x.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro U hU x
  rfl

@[simp]
theorem boundaryDiffeomorphOfFrontierSubset_symm_apply_val
    (C : SmoothBoundaryAtlas I n K) (D : SmoothBoundaryAtlas I m L)
    (hK : IsClosed K) (hL : IsClosed L) (hsub : frontier K ⊆ frontier L) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := D.toChartedSpace
    let _ := D.isManifold
    ∀ (U : TopologicalSpace.Opens (BoundaryManifold (𝓡∂ m) L))
      (hU : ∀ x : BoundaryManifold (𝓡∂ m) L, x ∈ U ↔ x.val.val ∈ frontier K)
      (x : U),
      ((C.boundaryDiffeomorphOfFrontierSubset D hK hL hsub U hU).symm x).val.val = x.val.val.val := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let _ := D.toChartedSpace
  let _ := D.isManifold
  dsimp only
  intro U hU x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
