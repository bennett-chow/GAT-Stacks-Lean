/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.OpenGluing

/-! # Continuous maps out of the actual gluing -/

public section
noncomputable section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace Set

namespace Smoothability.OpenGluing

universe u
variable {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {U : Opens X} {V : Opens Y} (e : U ≃ₜ V)

/-- Compatible continuous maps on the two pieces descend to their actual gluing. -/
@[expose] def desc (f : C(X, Z)) (g : C(Y, Z)) (h : ∀ x : U, f x = g (e x)) :
    C(OpenGluing e, Z) := by
  let D := openGluingData e
  let F : ∀ i : D.J, D.U i ⟶ TopCat.of Z := by
    rintro ⟨i⟩
    cases i
    · exact TopCat.ofHom f
    · exact TopCat.ofHom g
  have hc : ∀ i, D.toGlueData.diagram.fst i ≫ F i.1 =
      D.toGlueData.diagram.snd i ≫ F i.2 := by
    rintro ⟨⟨i⟩, ⟨j⟩⟩
    cases i <;> cases j
    · rfl
    · ext x
      exact h x
    · ext x
      change V at x
      change g x = f (e.symm x)
      simpa only [Homeomorph.apply_symm_apply] using (h (e.symm x)).symm
    · rfl
  exact (Multicoequalizer.desc D.toGlueData.diagram (TopCat.of Z) F hc).hom

@[simp]
theorem desc_left (f : C(X, Z)) (g : C(Y, Z)) (h : ∀ x : U, f x = g (e x)) (x : X) :
    desc e f g h (left e x) = f x := by
  exact congrArg (fun k : (openGluingData e).U ⟨false⟩ ⟶ TopCat.of Z => k x)
    (Multicoequalizer.π_desc (openGluingData e).toGlueData.diagram _ _ _ ⟨false⟩)

@[simp]
theorem desc_right (f : C(X, Z)) (g : C(Y, Z)) (h : ∀ x : U, f x = g (e x)) (y : Y) :
    desc e f g h (right e y) = g y := by
  exact congrArg (fun k : (openGluingData e).U ⟨true⟩ ⟶ TopCat.of Z => k y)
    (Multicoequalizer.π_desc (openGluingData e).toGlueData.diagram _ _ _ ⟨true⟩)

/-- A continuous map out of the gluing is determined on its two original pieces. -/
theorem hom_ext {f g : C(OpenGluing e, Z)}
    (hX : ∀ x, f (left e x) = g (left e x))
    (hY : ∀ y, f (right e y) = g (right e y)) : f = g := by
  ext z
  have hz : z ∈ range (left e) ∪ range (right e) := by rw [range_left_union_range_right]; trivial
  rcases hz with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact hX x
  · exact hY y

end Smoothability.OpenGluing
