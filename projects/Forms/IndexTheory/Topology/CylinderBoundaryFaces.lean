import IndexTheory.Topology.CylinderDomainAtlas
import IndexTheory.Topology.BoundaryModel
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.ConnectedComponents
import DifferentialGeometry.Topology.Manifold.SmoothBoundaryAtlas.Maps
import DifferentialGeometry.Geometry.Boundary.SmoothFactorization

/-! # The two actual boundary faces of a smooth cylinder

The maps below identify the lower and upper boundary components with the
original manifold. Their composites with the actual domain and boundary
inclusions are the literal maps x ↦ (x,a) and x ↦ (x,b).
-/

noncomputable section
open Set Manifold
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {a b : ℝ} (hab : a < b)


variable (C : SmoothBoundaryAtlas ((𝓡 n).prod 𝓘(ℝ, ℝ)) (n + 1) (univ ×ˢ Icc a b : Set (M × ℝ)))


/-- The boundary of the literal cylinder consists exactly of its two time faces. -/
theorem cylinder_isBoundaryPoint_iff (hab : a < b) (x : ↥(univ ×ˢ Icc a b : Set (M × ℝ))) :
    let _ := C.toChartedSpace
    (𝓡∂ (n + 1)).IsBoundaryPoint x ↔ x.val.2 = a ∨ x.val.2 = b := by
  let _ := C.toChartedSpace
  have h := C.isBoundaryPoint_iff_mem_frontier C.ambientChart_eq_zero_iff_mem_frontier x
  dsimp only at h ⊢
  rw [h]
  simp only [frontier_univ_prod_eq, frontier_Icc hab.le, mem_prod, mem_univ,
    true_and, mem_insert_iff, mem_singleton_iff]

/-- The lower face, as a canonical open component of the boundary manifold. -/
def cylinderLowerBoundary :
    let _ := C.toChartedSpace
    TopologicalSpace.Opens (BoundaryManifold (𝓡∂ (n + 1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ))) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact boundaryLevel (fun x : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => x.val.2) a b hab.ne
    (continuous_snd.comp continuous_subtype_val)
    (fun x hx => (C.cylinder_isBoundaryPoint_iff hab x).mp hx)

/-- The upper face, as a canonical open component of the boundary manifold. -/
def cylinderUpperBoundary :
    let _ := C.toChartedSpace
    TopologicalSpace.Opens (BoundaryManifold (𝓡∂ (n + 1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ))) := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact boundaryLevel (fun x : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => x.val.2) b a hab.ne.symm
    (continuous_snd.comp continuous_subtype_val)
    (fun x hx => ((C.cylinder_isBoundaryPoint_iff hab x).mp hx).symm)

/-- The actual lower boundary parametrization, including its smooth inverse. -/
def cylinderLowerBoundaryDiffeomorph :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    M ≃ₘ⟮𝓡 n, (HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1)))⟯ C.cylinderLowerBoundary hab := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact {
    toFun x := ⟨⟨⟨(x, a), ⟨mem_univ x, le_rfl, hab.le⟩⟩,
      (C.cylinder_isBoundaryPoint_iff hab _).mpr (Or.inl rfl)⟩, rfl⟩
    invFun y := y.val.val.val.1
    left_inv _ := rfl
    right_inv y := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl y.property.symm)))
    contMDiff_toFun := by
      apply (contMDiff_boundaryLevelInclusion_comp_iff
        (fun x : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => x.val.2) a b hab.ne (continuous_snd.comp continuous_subtype_val)
        (fun x hx => (C.cylinder_isBoundaryPoint_iff hab x).mp hx)).mp
      apply (C.contMDiff_iff_subtype_val _).mpr
      exact contMDiff_id.prodMk contMDiff_const
    contMDiff_invFun := contMDiff_fst.comp (C.contMDiff_subtype_val.comp
      (contMDiff_boundaryLevelInclusion (fun x : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => x.val.2) a b hab.ne
        (continuous_snd.comp continuous_subtype_val)
        (fun x hx => (C.cylinder_isBoundaryPoint_iff hab x).mp hx)))
  }

/-- The actual upper boundary parametrization, including its smooth inverse. -/
def cylinderUpperBoundaryDiffeomorph :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    M ≃ₘ⟮𝓡 n, (HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1)))⟯ C.cylinderUpperBoundary hab := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  exact {
    toFun x := ⟨⟨⟨(x, b), ⟨mem_univ x, hab.le, le_rfl⟩⟩,
      (C.cylinder_isBoundaryPoint_iff hab _).mpr (Or.inr rfl)⟩, rfl⟩
    invFun y := y.val.val.val.1
    left_inv _ := rfl
    right_inv y := Subtype.ext (Subtype.ext (Subtype.ext (Prod.ext rfl y.property.symm)))
    contMDiff_toFun := by
      apply (contMDiff_boundaryLevelInclusion_comp_iff
        (fun x : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => x.val.2) b a hab.ne.symm (continuous_snd.comp continuous_subtype_val)
        (fun x hx => ((C.cylinder_isBoundaryPoint_iff hab x).mp hx).symm)).mp
      apply (C.contMDiff_iff_subtype_val _).mpr
      exact contMDiff_id.prodMk contMDiff_const
    contMDiff_invFun := contMDiff_fst.comp (C.contMDiff_subtype_val.comp
      (contMDiff_boundaryLevelInclusion (fun x : ↥(univ ×ˢ Icc a b : Set (M × ℝ)) => x.val.2) b a hab.ne.symm
        (continuous_snd.comp continuous_subtype_val)
        (fun x hx => ((C.cylinder_isBoundaryPoint_iff hab x).mp hx).symm)))
  }

@[simp] theorem cylinderLowerBoundaryDiffeomorph_apply_val (x : M) :
    let _ := C.toChartedSpace
    (C.cylinderLowerBoundaryDiffeomorph hab x).val.val.val = (x, a) := rfl

@[simp] theorem cylinderUpperBoundaryDiffeomorph_apply_val (x : M) :
    let _ := C.toChartedSpace
    (C.cylinderUpperBoundaryDiffeomorph hab x).val.val.val = (x, b) := rfl

@[simp] theorem cylinderLowerBoundaryDiffeomorph_symm_apply :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (x : C.cylinderLowerBoundary hab),
    (C.cylinderLowerBoundaryDiffeomorph hab).symm x = x.val.val.val.1 := by
  dsimp only
  intro x
  rfl

@[simp] theorem cylinderUpperBoundaryDiffeomorph_symm_apply :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ (x : C.cylinderUpperBoundary hab),
    (C.cylinderUpperBoundaryDiffeomorph hab).symm x = x.val.val.val.1 := by
  dsimp only
  intro x
  rfl

/-- The two time faces cover the entire boundary. -/
theorem cylinder_boundary_faces_cover :
    let _ := C.toChartedSpace
    (C.cylinderLowerBoundary hab : Set (BoundaryManifold (𝓡∂ (n + 1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ)))) ∪
      C.cylinderUpperBoundary hab = univ  := by
  let _ := C.toChartedSpace
  ext x
  simp only [mem_union, mem_univ, iff_true]
  exact (C.cylinder_isBoundaryPoint_iff hab x.val).mp x.property

/-- Distinct time faces are disjoint. -/
theorem cylinder_boundary_faces_disjoint :
    let _ := C.toChartedSpace
    Disjoint (C.cylinderLowerBoundary hab : Set (BoundaryManifold (𝓡∂ (n + 1)) ↥(univ ×ˢ Icc a b : Set (M × ℝ))))
      (C.cylinderUpperBoundary hab)  := by
  let _ := C.toChartedSpace
  apply disjoint_left.mpr
  intro x hx hy
  exact hab.ne (hx.symm.trans hy)

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
