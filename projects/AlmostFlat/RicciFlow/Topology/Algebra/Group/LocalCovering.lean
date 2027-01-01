/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Topology.Covering.LocalQuotient
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.Clopen

/-! # Locally invertible group homomorphisms into connected groups

The image is an open and closed subgroup, hence the whole connected target.
The actual kernel acts freely on the source, with precisely the fibers as
orbits; local injectivity then gives an actual quotient covering.
-/

open Set Topology
namespace MonoidHom
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PreconnectedSpace H]

omit [IsTopologicalGroup G] in
/-- A locally homeomorphic group homomorphism into a connected target is
surjective; no density or surjectivity hypothesis is needed. -/
theorem surjective_of_isLocalHomeomorph (f : G →* H) (hf : IsLocalHomeomorph f) :
    Function.Surjective f := by
  have hopen : IsOpen (f.range : Set H) := by
    simpa only [MonoidHom.coe_range, image_univ] using hf.isOpenMap univ isOpen_univ
  have hall : (f.range : Set H) = univ :=
    (show IsClopen (f.range : Set H) from
      ⟨f.range.isClosed_of_isOpen hopen, hopen⟩).eq_univ ⟨1, f.range.one_mem⟩
  intro h
  have hh : h ∈ f.range := by
    change h ∈ (f.range : Set H)
    rw [hall]
    exact mem_univ h
  exact hh

/-- A locally homeomorphic group homomorphism into a connected group is a
covering, obtained from the free action of its actual kernel. -/
theorem isCoveringMap_of_isLocalHomeomorph (f : G →* H) (hf : IsLocalHomeomorph f) :
    IsCoveringMap f := by
  apply (hf.isQuotientCoveringMap_of_fibers (G := f.ker)
    (f.surjective_of_isLocalHomeomorph hf) ?_).isCoveringMap
  intro x y
  constructor
  · intro hxy
    refine ⟨⟨x * y⁻¹, ?_⟩, ?_⟩
    · change f (x * y⁻¹) = 1
      rw [map_mul, map_inv, hxy, mul_inv_cancel]
    · change x * y⁻¹ * y = x
      simp only [inv_mul_cancel_right]
  · rintro ⟨k, rfl⟩
    change f ((k : G) * y) = f y
    rw [map_mul, k.property, one_mul]

end MonoidHom
