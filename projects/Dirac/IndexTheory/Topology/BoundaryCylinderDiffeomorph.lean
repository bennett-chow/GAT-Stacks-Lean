import IndexTheory.Topology.BoundaryFrontierDiffeomorph

/-! # A cylinder parametrization of an actual smooth boundary -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Boundary

namespace DifferentialGeometry.Topology.SmoothBoundaryAtlas
variable {n : ℕ} {M L : Type*}
  [TopologicalSpace L] [ChartedSpace (EuclideanSpace ℝ (Fin n)) L]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]
  {K : Set M}

/-- The slice of an actual smooth cylinder is a diffeomorphism onto the smooth
boundary when that slice is exactly the frontier. Both maps retain their
ambient coordinate formulas. -/
def boundaryDiffeomorphOfCylinder
    (C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) K) (hK : IsClosed K)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (R : ℝ) (hsource : ∀ z : L, (z, R) ∈ p.source)
    (hfrontier : frontier K = range (fun z : L => p (z, R))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    L ≃ₘ⟮𝓡 n, HasSmoothBoundary.boundaryModel (𝓡∂ (n + 1))⟯
      BoundaryManifold (𝓡∂ (n + 1)) K := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  let e := C.boundaryFrontierHomeomorph hK
  have ht (x : BoundaryManifold (𝓡∂ (n + 1)) K) : x.val.val ∈ p.target := by
    have hx := (e x).property
    change x.val.val ∈ frontier K at hx
    rw [hfrontier] at hx
    obtain ⟨z, hz⟩ := hx
    rw [← hz]
    exact p.map_source (hsource z)
  have hs (x : BoundaryManifold (𝓡∂ (n + 1)) K) : (p.symm x.val.val).2 = R := by
    have hx := (e x).property
    change x.val.val ∈ frontier K at hx
    rw [hfrontier] at hx
    obtain ⟨z, hz⟩ := hx
    change (p.symm x.val.val).2 = R
    rw [← hz]
    exact congrArg Prod.snd (p.left_inv (hsource z))
  refine {
    toFun := fun z => e.symm ⟨p (z, R), by rw [hfrontier]; exact mem_range_self z⟩
    invFun := fun x => (p.symm x.val.val).1
    left_inv := fun z => congrArg Prod.fst (p.left_inv (hsource z))
    right_inv := fun x => ?_
    contMDiff_toFun := ?_
    contMDiff_invFun := ?_ }
  · apply Subtype.ext
    apply Subtype.ext
    change p ((p.symm x.val.val).1, R) = x.val.val
    rw [← hs x, Prod.mk.eta]
    exact p.right_inv (ht x)
  · apply contMDiff_boundaryInclusion_comp_iff.mp
    apply (C.contMDiff_iff_subtype_val _).mpr
    change ContMDiff (𝓡 n) (𝓡 (n + 1)) ∞ (fun z : L => p (z, R))
    intro z
    exact (p.contMDiffOn_toFun.contMDiffAt
      (p.open_source.mem_nhds (hsource z))).comp z
        ((contMDiff_id.prodMk contMDiff_const) z)
  · apply (show ContMDiff ((𝓡 n).prod 𝓘(ℝ)) (𝓡 n) ∞
        (Prod.fst : L × ℝ → L) from contMDiff_fst).comp
    intro x
    exact (p.contMDiffOn_invFun.contMDiffAt
      (p.open_target.mem_nhds (ht x))).comp x
        ((C.contMDiff_subtype_val.comp boundaryInclusion_contMDiff) x)

@[simp] theorem boundaryDiffeomorphOfCylinder_apply_val
    (C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) K) (hK : IsClosed K)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (R : ℝ) (hsource : ∀ z : L, (z, R) ∈ p.source)
    (hfrontier : frontier K = range (fun z : L => p (z, R))) (z : L) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    (C.boundaryDiffeomorphOfCylinder hK p R hsource hfrontier z).val.val = p (z, R) := rfl

@[simp] theorem boundaryDiffeomorphOfCylinder_symm_apply
    (C : SmoothBoundaryAtlas (𝓡 (n + 1)) (n + 1) K) (hK : IsClosed K)
    (p : PartialDiffeomorph ((𝓡 n).prod 𝓘(ℝ)) (𝓡 (n + 1)) (L × ℝ) M ∞)
    (R : ℝ) (hsource : ∀ z : L, (z, R) ∈ p.source)
    (hfrontier : frontier K = range (fun z : L => p (z, R))) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    ∀ x : BoundaryManifold (𝓡∂ (n + 1)) K,
      (C.boundaryDiffeomorphOfCylinder hK p R hsource hfrontier).symm x =
        (p.symm x.val.val).1 := by
  let _ := C.toChartedSpace
  let _ := C.isManifold
  dsimp only
  intro x
  rfl

end DifferentialGeometry.Topology.SmoothBoundaryAtlas
