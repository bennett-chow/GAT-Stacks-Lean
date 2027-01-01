/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.IsLocalHomeomorph.CompactFiberSum

/-! # Actual support equivalences for disjoint inverse-branch families

The nonzero branches are equivalent to the actual nonzero weighted fiber.
This matches two local enumerations on overlaps without identifying distinct
branches merely because some downstream sample values coincide.
-/

noncomputable section
namespace OpenPartialHomeomorph
variable {X Y A ι : Type*} [TopologicalSpace X] [TopologicalSpace Y] [Zero A]
  (f : X → Y) (w : X → A) (b : ι → OpenPartialHomeomorph X Y) (y : Y)
  (hf : ∀ i, f = b i) (hy : ∀ i, y ∈ (b i).target)
  (hd : Pairwise (fun i j => Disjoint (b i).source (b j).source))
  (hc : ∀ x, w x ≠ 0 → f x = y → ∃ i, x ∈ (b i).source)

include hf hy hd hc in
/-- The equivalence sends each nonzero branch to its actual inverse image.
Disjointness proves injectivity, while capture of the support proves
surjectivity. No finiteness of either the index set or the fiber is assumed. -/
def inverseBranchSupportEquiv :
    {i : ι // w ((b i).symm y) ≠ 0} ≃ {x : X // f x = y ∧ w x ≠ 0} := by
  let F : {i : ι // w ((b i).symm y) ≠ 0} → {x : X // f x = y ∧ w x ≠ 0} := fun i =>
    ⟨(b i).symm y, (congrFun (hf i) ((b i).symm y)).trans ((b i).right_inv (hy i)),
      i.property⟩
  apply Equiv.ofBijective F
  constructor
  · intro i j hij
    apply Subtype.ext
    have hv : (b i).symm y = (b j).symm y := congrArg Subtype.val hij
    by_contra hne
    exact Set.disjoint_left.mp (hd hne) ((b i).map_target (hy i))
      (hv ▸ (b j).map_target (hy j))
  · intro x
    obtain ⟨i, hi⟩ := hc x x.property.2 x.property.1
    have hv : (b i).symm y = x := by
      exact (congrArg (b i).symm x.property.1.symm).trans
        ((congrArg (b i).symm (congrFun (hf i) x)).trans ((b i).left_inv hi))
    refine ⟨⟨i, ?_⟩, Subtype.ext hv⟩
    rw [hv]
    exact x.property.2

/-- The support equivalence preserves the literal branch point. -/
theorem inverseBranchSupportEquiv_apply (i : {i : ι // w ((b i).symm y) ≠ 0}) :
    (inverseBranchSupportEquiv f w b y hf hy hd hc i : X) = (b i).symm y := rfl

end OpenPartialHomeomorph
