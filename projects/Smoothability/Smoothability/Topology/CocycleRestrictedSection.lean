/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.CocycleBundleDivision

/-!
# Sections trivialize restrictions of the original cocycle principal bundle

The target is the subtype of the original total space over the specified base
subset. Its topology is the original subtype topology. The construction reuses
the accepted pullback trivialization and removes its redundant base coordinate.
-/

public section
noncomputable section

open Bundle Set TopologicalSpace

namespace Smoothability

/-- Pulling a continuous map back to a subset is its original inverse-image subspace. -/
@[expose] def pullbackSubtypeValHomeomorph {X P : Type*}
    [TopologicalSpace X] [TopologicalSpace P] (p : C(P, X)) (A : Set X) :
    {z : A × P // (z.1 : X) = p z.2} ≃ₜ {z : P // p z ∈ A} where
  toFun z := ⟨z.val.2, z.property ▸ z.val.1.property⟩
  invFun z := ⟨(⟨p z.val, z.property⟩, z.val), rfl⟩
  left_inv z := by
    apply Subtype.ext
    apply Prod.ext
    · exact Subtype.ext z.property.symm
    · rfl
  right_inv z := rfl
  continuous_toFun := (continuous_snd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    (((p.continuous.comp continuous_subtype_val).subtype_mk _).prodMk
      continuous_subtype_val).subtype_mk _

variable {X ι G : Type*} [TopologicalSpace X] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (U : ι → Opens X) (hU : ⋃ i, (U i : Set X) = univ)
  (g : CechContinuousCochain (fun i => (U i : Set X)) G 1)
  (hg : IsCechOneCocycle (fun i => (U i : Set X)) g)

local notation "Z" => cechCocycleBundleCore U g hg hU

variable (A : Set X) (s : C(A, (cechCocycleBundleCore U g hg hU).TotalSpace))
  (hs : ∀ x, (s x).proj = x.val)

/-- A section on any subset trivializes the actual restricted principal bundle.
The subset need not be open or closed. -/
@[expose] def cechCocycleBundleRestrictedSectionHomeomorph
    (s : C(A, (Z).TotalSpace)) (hs : ∀ x, (s x).proj = x.val) :
    A × G ≃ₜ {p : (Z).TotalSpace // p.proj ∈ A} := by
  let projection : C((Z).TotalSpace, X) := ⟨(Z).proj, (Z).continuous_proj⟩
  let f : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  exact (cechCocycleBundlePullbackSectionHomeomorph U hU g hg f s hs).trans
    (pullbackSubtypeValHomeomorph projection A)

/-- The restricted trivialization is the original principal right action. -/
@[simp]
theorem cechCocycleBundleRestrictedSectionHomeomorph_apply (x : A) (a : G) :
    (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs (x, a)).val =
      cechCocycleBundleRightTranslation U hU g hg a (s x) := rfl

/-- The trivialization preserves the original bundle projection. -/
@[simp]
theorem cechCocycleBundleRestrictedSectionHomeomorph_proj (p : A × G) :
    (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs p).val.proj =
      (p.1 : X) := hs p.1

/-- The inverse keeps the original base point, viewed in the specified subset. -/
@[simp]
theorem cechCocycleBundleRestrictedSectionHomeomorph_symm_fst
    (p : {p : (Z).TotalSpace // p.proj ∈ A}) :
    ((cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs).symm p).1 =
      ⟨p.val.proj, p.property⟩ := rfl

/-- The inverse group coordinate is division in the original cocycle bundle. -/
theorem cechCocycleBundleRestrictedSectionHomeomorph_symm_snd
    (p : {p : (Z).TotalSpace // p.proj ∈ A}) :
    ((cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs).symm p).2 =
      cechCocycleBundleDivision U hU g hg
        ⟨(s ⟨p.val.proj, p.property⟩, p.val), hs ⟨p.val.proj, p.property⟩⟩ := rfl

/-- Right multiplication of the product coordinate is the original right action. -/
theorem cechCocycleBundleRestrictedSectionHomeomorph_equivariant
    (x : A) (a k : G) :
    (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs (x, a * k)).val =
      cechCocycleBundleRightTranslation U hU g hg k
        (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs (x, a)).val :=
  (cechCocycleBundleRightTranslation_mul U hU g hg a k (s x)).symm

/-- Restricting the section restricts the actual trivialization, as an equality
in the original total space. This applies in particular to an intersection of
two closed base sets. -/
theorem cechCocycleBundleRestrictedSectionHomeomorph_restrict
    (B : Set X) (hBA : B ⊆ A) (x : B) (a : G) :
    (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg B
      (s.comp (ContinuousMap.inclusion hBA))
      (fun y => hs (Set.inclusion hBA y)) (x, a)).val =
      (cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs
        (Set.inclusion hBA x, a)).val := rfl

/-- On an overlap, the inverse coordinate for `t` is the inverse coordinate for
`s` multiplied on the left by the original division from `t` to `s`. -/
theorem cechCocycleBundleRestrictedSectionHomeomorph_overlap_coordinate
    (B : Set X) (t : C(B, (Z).TotalSpace)) (ht : ∀ x, (t x).proj = x.val)
    (p : (Z).TotalSpace) (hpA : p.proj ∈ A) (hpB : p.proj ∈ B) :
    ((cechCocycleBundleRestrictedSectionHomeomorph U hU g hg B t ht).symm
      ⟨p, hpB⟩).2 =
      cechCocycleBundleDivision U hU g hg
        ⟨(t ⟨p.proj, hpB⟩, s ⟨p.proj, hpA⟩),
          (ht ⟨p.proj, hpB⟩).trans (hs ⟨p.proj, hpA⟩).symm⟩ *
        ((cechCocycleBundleRestrictedSectionHomeomorph U hU g hg A s hs).symm
          ⟨p, hpA⟩).2 := by
  change (id (α := G) (t ⟨p.proj, hpB⟩).2)⁻¹ * (id (α := G) p.2) =
    ((id (α := G) (t ⟨p.proj, hpB⟩).2)⁻¹ *
      (id (α := G) (s ⟨p.proj, hpA⟩).2)) *
    ((id (α := G) (s ⟨p.proj, hpA⟩).2)⁻¹ * (id (α := G) p.2))
  simp only [mul_assoc, mul_inv_cancel_left]

end Smoothability
