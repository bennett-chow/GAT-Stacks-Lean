/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.Category.TopCat.GlueData

/-! # Gluing two spaces along a homeomorphism of open subsets -/

public section

noncomputable section

open CategoryTheory Topology TopologicalSpace Set

namespace Smoothability

universe u
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {U : Opens X} {V : Opens Y}

/-- The two-chart gluing data associated to a homeomorphism of open subsets. -/
@[expose] def openGluingData (e : U ≃ₜ V) : TopCat.GlueData.{u} :=
  TopCat.GlueData.mk' {
  J := ULift.{u} Bool
  U i := if i.down then TopCat.of Y else TopCat.of X
  V
    | ⟨false⟩, ⟨false⟩ => ⊤
    | ⟨false⟩, ⟨true⟩ => U
    | ⟨true⟩, ⟨false⟩ => V
    | ⟨true⟩, ⟨true⟩ => ⊤
  t
    | ⟨false⟩, ⟨false⟩ => 𝟙 _
    | ⟨false⟩, ⟨true⟩ => TopCat.ofHom ⟨e, e.continuous⟩
    | ⟨true⟩, ⟨false⟩ => TopCat.ofHom ⟨e.symm, e.symm.continuous⟩
    | ⟨true⟩, ⟨true⟩ => 𝟙 _
  V_id := by rintro ⟨i⟩; cases i <;> rfl
  t_id := by rintro ⟨i⟩; cases i <;> rfl
  t_inter := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ x hx
    cases i <;> cases j <;> cases k
    all_goals first | exact hx | exact Set.mem_univ _ | exact (e x).property |
      exact (e.symm x).property
  cocycle := by
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ x hx
    cases i <;> cases j <;> cases k
    all_goals first | rfl | exact congrArg Subtype.val (e.symm_apply_apply x) |
      exact congrArg Subtype.val (e.apply_symm_apply x)
 }

/-- The topological space obtained by identifying the two open subsets using `e`. -/
@[expose] def OpenGluing (e : U ≃ₜ V) : Type u := (openGluingData e).toGlueData.glued

namespace OpenGluing

variable (e : U ≃ₜ V)

instance : TopologicalSpace (OpenGluing e) :=
  inferInstanceAs (TopologicalSpace (openGluingData e).toGlueData.glued)

/-- The first piece as a continuous map into the glued space. -/
@[expose] def left : C(X, OpenGluing e) := ((openGluingData e).toGlueData.ι ⟨false⟩).hom

/-- The second piece as a continuous map into the glued space. -/
@[expose] def right : C(Y, OpenGluing e) := ((openGluingData e).toGlueData.ι ⟨true⟩).hom

/-- Each original piece embeds as an open subset. -/
theorem isOpenEmbedding_left : IsOpenEmbedding (left e) :=
  (openGluingData e).ι_isOpenEmbedding ⟨false⟩

/-- Each original piece embeds as an open subset. -/
theorem isOpenEmbedding_right : IsOpenEmbedding (right e) :=
  (openGluingData e).ι_isOpenEmbedding ⟨true⟩

/-- Equality across the two pieces is exactly the prescribed overlap identification. -/
theorem left_eq_right_iff (x : X) (y : Y) :
    left e x = right e y ↔ ∃ z : U, (z : X) = x ∧ (e z : Y) = y := by
  exact (openGluingData e).ι_eq_iff_rel ⟨false⟩ ⟨true⟩ x y

/-- The gluing makes the specified overlap diagram commute. -/
@[simp]
theorem left_overlap (z : U) : left e z = right e (e z) :=
  (left_eq_right_iff e z (e z)).mpr ⟨z, rfl, rfl⟩

/-- Every point lies in one of the two original open pieces. -/
theorem range_left_union_range_right : range (left e) ∪ range (right e) = univ := by
  apply univ_subset_iff.mp
  intro z _
  obtain ⟨⟨i⟩, x, hx⟩ := (openGluingData e).ι_jointly_surjective z
  cases i
  · exact Or.inl ⟨x, hx⟩
  · exact Or.inr ⟨x, hx⟩

/-- The first piece, identified with its actual open image. -/
@[expose] def leftHomeomorph : X ≃ₜ range (left e) :=
  (isOpenEmbedding_left e).isEmbedding.toHomeomorph

/-- The second piece, identified with its actual open image. -/
@[expose] def rightHomeomorph : Y ≃ₜ range (right e) :=
  (isOpenEmbedding_right e).isEmbedding.toHomeomorph

@[simp]
theorem coe_leftHomeomorph (x : X) : (leftHomeomorph e x : OpenGluing e) = left e x := rfl

@[simp]
theorem coe_rightHomeomorph (y : Y) : (rightHomeomorph e y : OpenGluing e) = right e y := rfl

private theorem range_overlap :
    range (fun z : U => left e (z : X)) = range (left e) ∩ range (right e) := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨⟨x, rfl⟩, ⟨e x, (left_overlap e x).symm⟩⟩
  · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
    obtain ⟨w, hw, _⟩ := (left_eq_right_iff e x y).mp hy.symm
    exact ⟨w, congrArg (left e) hw⟩

/-- The common open subset is homeomorphic to the actual intersection of the two images. -/
def overlapHomeomorph : U ≃ₜ ↥(range (left e) ∩ range (right e)) :=
  ((isOpenEmbedding_left e).comp U.isOpen.isOpenEmbedding_subtypeVal).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr (range_overlap e))

@[simp]
theorem coe_overlapHomeomorph (z : U) :
    (overlapHomeomorph e z : OpenGluing e) = left e z := by rfl

/-- The actual overlap relation, viewed in the product of the original pieces. -/
@[expose] def overlapGraph : Set (X × Y) := range fun z : U => ((z : X), (e z : Y))

/-- Hausdorffness of the glued space is precisely closedness of the overlap graph. -/
theorem t2Space_iff_isClosed_overlapGraph [T2Space X] [T2Space Y] :
    T2Space (OpenGluing e) ↔ IsClosed (overlapGraph e) := by
  let D := openGluingData e
  have hG : D.chartRel ⟨false⟩ ⟨true⟩ = overlapGraph e := by
    ext ⟨x, y⟩
    change X at x
    change Y at y
    refine (TopCat.GlueData.mem_chartRel_iff (D := D)).trans ?_
    change left e x = right e y ↔ ∃ z : U, ((z : X), (e z : Y)) = (x, y)
    simp only [left_eq_right_iff, Prod.mk.injEq]
  have hG' : D.chartRel ⟨true⟩ ⟨false⟩ = Prod.swap ⁻¹' overlapGraph e := by
    ext ⟨y, x⟩
    change Y at y
    change X at x
    refine (TopCat.GlueData.mem_chartRel_iff (D := D)).trans ?_
    change right e y = left e x ↔ (x, y) ∈ overlapGraph e
    rw [eq_comm, left_eq_right_iff]
    change (∃ z : U, (z : X) = x ∧ (e z : Y) = y) ↔
      ∃ z : U, ((z : X), (e z : Y)) = (x, y)
    simp only [Prod.mk.injEq]
  have hXX : D.chartRel ⟨false⟩ ⟨false⟩ = {p : X × X | p.1 = p.2} := by
    ext p
    exact (TopCat.GlueData.mem_chartRel_iff (D := D)).trans
      (D.ι_injective ⟨false⟩).eq_iff
  have hYY : D.chartRel ⟨true⟩ ⟨true⟩ = {p : Y × Y | p.1 = p.2} := by
    ext p
    exact (TopCat.GlueData.mem_chartRel_iff (D := D)).trans
      (D.ι_injective ⟨true⟩).eq_iff
  change T2Space D.toGlueData.glued ↔ _
  rw [D.t2Space_iff_isClosed_chartRel]
  constructor
  · intro h
    have hc := h ⟨false⟩ ⟨true⟩
    rw [hG] at hc
    exact hc
  · intro h
    rintro ⟨i⟩ ⟨j⟩
    cases i <;> cases j
    · rw [hXX]
      change IsClosed {p : X × X | p.1 = p.2}
      exact isClosed_eq continuous_fst continuous_snd
    · rw [hG]
      exact h
    · rw [hG']
      exact h.preimage continuous_swap
    · rw [hYY]
      change IsClosed {p : Y × Y | p.1 = p.2}
      exact isClosed_eq continuous_fst continuous_snd

end OpenGluing
end Smoothability
