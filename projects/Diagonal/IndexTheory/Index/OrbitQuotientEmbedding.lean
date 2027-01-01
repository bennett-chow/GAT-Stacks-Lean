import IndexTheory.Index.OrbitLinePullback
import Mathlib.Topology.Maps.OpenQuotient

noncomputable section
set_option Elab.async false
namespace IndexTheory.Index.OrbitQuotientEmbedding
open Set Topology OrbitPrincipalFiber
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [MulAction Circle X] [MulAction Circle Y]
  (j : Y → X) (hj : ∀ (z : Circle) y, j (z • y)=z • j y)

omit [TopologicalSpace X] [TopologicalSpace Y] in
theorem range_baseMap : Set.range (OrbitLinePullback.baseMap j hj)=
    projection '' Set.range j := by
  ext q
  constructor
  · rintro ⟨r,rfl⟩
    induction r using Quotient.inductionOn with
    | h y => exact ⟨j y,⟨y,rfl⟩,rfl⟩
  · rintro ⟨x,⟨y,rfl⟩,rfl⟩
    exact ⟨projection y,rfl⟩

variable [ContinuousConstSMul Circle X]

include hj in
/-- Every genuine equivariant embedding induces an embedding of the original
orbit quotients. No compactness of the source, freeness or manifold hypothesis
is required. The image is saturated by the actual group action. -/
theorem isEmbedding_baseMap (he : IsEmbedding j) :
    IsEmbedding (OrbitLinePullback.baseMap j hj) := by
  apply isEmbedding_of_isOpenQuotientMap_of_isInducing j
    (OrbitLinePullback.baseMap j hj) (projection (X := Y)) (projection (X := X))
    rfl he.isInducing isQuotientMap_quotient_mk'
    MulAction.isOpenQuotientMap_quotientMk (OrbitLinePullback.baseMap_injective j hj he.injective)
  rintro x ⟨v,⟨y,rfl⟩,h⟩
  obtain ⟨z,hz⟩ := Quotient.exact h
  refine ⟨z⁻¹ • y,?_⟩
  rw [hj,← hz,inv_smul_smul]

include hj in
/-- An actual invariant open inclusion stays open after passage to the actual
orbit quotient, with no appeal to compactness or a substituted base space. -/
theorem isOpenEmbedding_baseMap (he : IsOpenEmbedding j) :
    IsOpenEmbedding (OrbitLinePullback.baseMap j hj) := by
  refine ⟨isEmbedding_baseMap j hj he.isEmbedding,?_⟩
  rw [range_baseMap]
  exact MulAction.isOpenQuotientMap_quotientMk.isOpenMap _ he.isOpen_range

end IndexTheory.Index.OrbitQuotientEmbedding
#lint- only unusedArguments simpNF synTaut
