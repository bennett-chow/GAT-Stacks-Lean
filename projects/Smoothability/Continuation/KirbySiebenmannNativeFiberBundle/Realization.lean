import Continuation.KirbySiebenmannNativeFiberBundle.Trivialization
import Mathlib.Topology.FiberBundle.Basic

/-! A mathlib fiber bundle on the literal fibers of the original diagonal neighborhood. -/
noncomputable section
open Bundle Set Topology TopologicalSpace
namespace Smoothability
open IndexTheory.Donaldson
variable {M : Type*} [TopologicalSpace M]

/-- The original geometric fiber as a subspace of the point manifold. -/
abbrev diagonalNeighborhoodFiber (N : Opens (M × M)) (x : M) := {y : M // (x, y) ∈ N}

/-- The canonical pairing equivalence carries each point of the dependent total space
to the very same ordered pair in the original neighborhood. -/
def diagonalNeighborhoodPairEquiv (F : Type*) (N : Opens (M × M)) :
    TotalSpace F (diagonalNeighborhoodFiber N) ≃ N where
  toFun z := ⟨(z.proj, z.snd.val), z.snd.property⟩
  invFun z := ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The total topology is pulled back from the actual open subset of the product. -/
@[instance_reducible] def diagonalNeighborhoodTotalTopology (F : Type*) (N : Opens (M × M)) :
    TopologicalSpace (TotalSpace F (diagonalNeighborhoodFiber N)) :=
  TopologicalSpace.induced (diagonalNeighborhoodPairEquiv F N) inferInstance

/-- The literal pairing of base point and fiber point is a homeomorphism. -/
def diagonalNeighborhoodPairHomeomorph (F : Type*) (N : Opens (M × M)) :
    let _ := diagonalNeighborhoodTotalTopology F N
    TotalSpace F (diagonalNeighborhoodFiber N) ≃ₜ N :=
  let _ := diagonalNeighborhoodTotalTopology F N
  (diagonalNeighborhoodPairEquiv F N).toHomeomorphOfIsInducing
    (IsInducing.induced (diagonalNeighborhoodPairEquiv F N))

/-- A compact Hausdorff topological four-manifold admits a genuine mathlib fiber bundle
with literal fiber {y | (x,y) ∈ N}. Its total space is paired homeomorphically with
the original open diagonal neighborhood, each fiber has its inherited topology as a
subspace of M, and every selected local chart carries the original diagonal to zero. -/
theorem exists_native_diagonal_fiber_bundle [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] :
    ∃ N : Opens (M × M), ∃ hN : ∀ y : M, (y, y) ∈ N,
      let _ := diagonalNeighborhoodTotalTopology Model4 N
      ∃ b : FiberBundle Model4 (diagonalNeighborhoodFiber N),
        let _ := b
        ∀ p x : M, x ∈ (trivializationAt Model4 (diagonalNeighborhoodFiber N) p).baseSet →
          trivializationAt Model4 (diagonalNeighborhoodFiber N) p
            (⟨x, ⟨x, hN x⟩⟩ : TotalSpace Model4 (diagonalNeighborhoodFiber N)) = (x, 0) := by
  obtain ⟨N, hN, A, hbase, hzero⟩ := exists_diagonal_trivialization_atlas (M := M)
  let _ := diagonalNeighborhoodTotalTopology Model4 N
  let H := diagonalNeighborhoodPairHomeomorph Model4 N
  let T : M → Bundle.Trivialization Model4
      (TotalSpace.proj : TotalSpace Model4 (diagonalNeighborhoodFiber N) → M) :=
    fun x => (A x).compHomeomorph H
  have hind (x : M) :
      IsInducing (@TotalSpace.mk M Model4 (diagonalNeighborhoodFiber N) x) := by
    let i := fun z : TotalSpace Model4 (diagonalNeighborhoodFiber N) => (H z).val
    have hi : IsInducing i := (N.isOpenEmbedding'.isEmbedding.comp H.isEmbedding).isInducing
    apply hi.of_comp_iff.mp
    exact ((isEmbedding_prodMkRight x).comp IsEmbedding.subtypeVal).isInducing
  let b : FiberBundle Model4 (diagonalNeighborhoodFiber N) :=
    { totalSpaceMk_isInducing' := hind
      trivializationAtlas' := range T
      trivializationAt' := T
      mem_baseSet_trivializationAt' := hbase
      trivialization_mem_atlas' := fun x => ⟨x, rfl⟩ }
  exact ⟨N, hN, b, hzero⟩

end Smoothability
