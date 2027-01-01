import Continuation.KirbySiebenmannCosets.Fiber

/-! Relative horn lifting of the genuine projection onto the finite-stage coset simplicial set. -/
noncomputable section
open CategoryTheory SSet HomotopicalAlgebra
open scoped Simplicial
open SSet.modelCategoryQuillen
namespace Smoothability.TopologicalHomeomorphismFamily

universe u
variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] {X : SSet.{u}}

private def familyAt (s : X ⟶ simplicialSet F) (n : SimplexCategoryᵒᵖ) (z : X.obj n) :
    TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n.unop) F := s.app n z

omit [NormedSpace ℝ F] in
private theorem familyAt_naturality (s : X ⟶ simplicialSet F) {n m : SimplexCategoryᵒᵖ}
    (f : n ⟶ m) (z : X.obj n) :
    familyAt s m (X.map f z) =
      pullback (SimplexCategory.toTop₀.map f.unop).hom (familyAt s n z) :=
  ConcreteCategory.congr_hom (s.naturality f) z

private def plDifference (s t : X ⟶ simplicialSet F)
    (h : s ≫ topPLProjection F = t ≫ topPLProjection F) :
    X ⟶ plSimplicial F ⋙ forget GrpCat where
  app n := ↾fun z => (⟨(familyAt s n z)⁻¹ * familyAt t n z,
    (topPLProjection_eq_iff F n.unop _ _).mp (congrArg
      (fun k : X ⟶ topPLCosetSSet F => k.app n z) h)⟩ : simplexPLSubgroup F n.unop)
  naturality := by
    intro n m f
    ext z
    apply Subtype.ext
    change (familyAt s m (X.map f z))⁻¹ * familyAt t m (X.map f z) =
      pullback (SimplexCategory.toTop₀.map f.unop).hom ((familyAt s n z)⁻¹ * familyAt t n z)
    rw [familyAt_naturality, familyAt_naturality, map_mul, map_inv]

private def adjust (s : X ⟶ simplicialSet F) (p : X ⟶ plSimplicial F ⋙ forget GrpCat) :
    X ⟶ simplicialSet F where
  app n := ↾fun z => familyAt s n z * (p.app n z : simplexPLSubgroup F n.unop).val
  naturality := by
    intro n m f
    ext z
    have hp := congrArg Subtype.val (ConcreteCategory.congr_hom (p.naturality f) z)
    change (p.app m (X.map f z) : simplexPLSubgroup F m.unop).val =
      pullback (SimplexCategory.toTop₀.map f.unop).hom
        (p.app n z : simplexPLSubgroup F n.unop).val at hp
    change familyAt s m (X.map f z) * (p.app m (X.map f z) : simplexPLSubgroup F m.unop).val =
      pullback (SimplexCategory.toTop₀.map f.unop).hom
        (familyAt s n z * (p.app n z : simplexPLSubgroup F n.unop).val)
    rw [familyAt_naturality, hp, map_mul]

private theorem adjust_projection (s : X ⟶ simplicialSet F)
    (p : X ⟶ plSimplicial F ⋙ forget GrpCat) :
    adjust s p ≫ topPLProjection F = s ≫ topPLProjection F := by
  apply SSet.hom_ext
  intro n
  ext z
  exact QuotientGroup.mk_mul_of_mem (familyAt s n z) (p.app n z : simplexPLSubgroup F n.unop).2

/-- The actual projection onto the homogeneous simplicial set lifts every horn over
its prescribed simplex. The correction takes values in the genuine jointly PL subgroup. -/
theorem topPLProjection_fibration (F : Type u) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Fibration (topPLProjection F) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ h
  simp only [J, MorphismProperty.iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  refine ⟨fun {a b} sq => ?_⟩
  obtain ⟨e, he⟩ := topPLProjection_surjective F ⦋n + 1⦌ (yonedaEquiv b)
  let s : Δ[n + 1] ⟶ simplicialSet F := yonedaEquiv.symm e
  have hs : s ≫ topPLProjection F = b := by
    rw [show s = yonedaEquiv.symm e from rfl, yonedaEquiv_symm_comp, he, Equiv.symm_apply_apply]
  let j := (horn.{u} (n + 1) i).ι
  have hqa : (j ≫ s) ≫ topPLProjection F = a ≫ topPLProjection F := by
    rw [Category.assoc, hs]
    exact sq.w.symm
  let d := plDifference (j ≫ s) a hqa
  obtain ⟨p, hp⟩ := KanComplex.hornFilling d
  refine ⟨⟨{ l := adjust s p, fac_right := (adjust_projection s p).trans hs, fac_left := ?_ }⟩⟩
  apply SSet.hom_ext
  intro k
  ext z
  have hd := congrArg (fun t : (horn.{u} (n + 1) i : SSet) ⟶ plSimplicial F ⋙ forget GrpCat =>
    (t.app k z : simplexPLSubgroup F k.unop).val) hp
  change (familyAt s k (j.app k z))⁻¹ * familyAt a k z =
    (p.app k (j.app k z) : simplexPLSubgroup F k.unop).val at hd
  change familyAt s k (j.app k z) * (p.app k (j.app k z) : simplexPLSubgroup F k.unop).val =
    familyAt a k z
  rw [← hd, mul_inv_cancel_left]

end Smoothability.TopologicalHomeomorphismFamily
