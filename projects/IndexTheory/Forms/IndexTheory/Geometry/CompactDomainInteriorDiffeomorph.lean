import IndexTheory.Geometry.ProductNeckCylindricalEnd

/-! # Identifying the two smooth interiors of a compact domain -/
noncomputable section
open Set Manifold DifferentialGeometry TopologicalSpace
open DifferentialGeometry.Manifold DifferentialGeometry.Topology
open IndexTheory.Topology
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  {K : Set M}

/-- The interior defined by a smooth boundary atlas is canonically diffeomorphic to the
ambient open interior, by the actual double subtype inclusion. -/
def interiorToAmbientDiffeomorph (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    Diffeomorph (𝓡 4) (𝓡 4) (interiorOpens (n := 3) (M := K))
      (⟨interior K,isOpen_interior⟩ : Opens M) ∞ := by
  intro _ _ _
  let U : Opens M := ⟨interior K,isOpen_interior⟩
  have hfU (x : interiorOpens (n := 3) (M := K)) : x.val.val ∈ U :=
    (mem_interiorOpens_iff_of_atlas C hzero x.val).mp x.property
  let f : interiorOpens (n := 3) (M := K) → U := fun x => ⟨x.val.val,hfU x⟩
  have hf : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ f := fun x =>
    isLocalDiffeomorphAt_subtypeCodRestrict hfU (isLocalDiffeomorph_interiorOpens_val C hzero x)
  apply hf.diffeomorphOfBijective
  constructor
  · intro x y hxy
    have he : x.val.val = y.val.val := congrArg (fun z : U => z.val) hxy
    exact Subtype.ext (Subtype.ext he)
  · intro y
    let x : K := ⟨y,interior_subset y.property⟩
    refine ⟨⟨x,(mem_interiorOpens_iff_of_atlas C hzero x).mpr y.property⟩,rfl⟩

/-- The canonical interior identification preserves the ambient point exactly. -/
@[simp] theorem interiorToAmbientDiffeomorph_apply (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    ∀ x : interiorOpens (n := 3) (M := K),
      ((interiorToAmbientDiffeomorph C hzero) x).val = x.val.val := by
  intro _ _ _ x
  rfl

/-- The inverse interior identification preserves the same ambient point. -/
@[simp] theorem interiorToAmbientDiffeomorph_symm_apply (C : SmoothBoundaryAtlas (𝓡 4) 4 K)
    (hzero : ∀ x : K, C.ambientChart x x.val 0 = 0 ↔ x.val ∈ frontier K) :
    let _ := C.toChartedSpace
    let _ := C.isManifold
    let _ := interiorOpensChartedSpace (n := 3) (M := K)
    ∀ x : (⟨interior K,isOpen_interior⟩ : Opens M),
      ((interiorToAmbientDiffeomorph C hzero).symm x).val.val = x.val := by
  intro _ _ _ x
  exact congrArg Subtype.val ((interiorToAmbientDiffeomorph C hzero).apply_symm_apply x)

end IndexTheory

end
