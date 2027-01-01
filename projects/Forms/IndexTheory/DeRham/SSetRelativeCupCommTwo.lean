import IndexTheory.DeRham.SSetCupCommTwo
import IndexTheory.DeRham.SSetRelativeCohomology

/-! # Degree-two commutativity for relative cup products -/

noncomputable section

namespace IndexTheory.DeRham

universe u

/-- The relative product of two degree-two relative classes is independent of their order. -/
theorem ssetRelativeCohomologyCup_comm_two (P : SSetPair.{u})
    (x y : ssetRelativeCohomology P 2) :
    ssetRelativeCohomologyCup P 2 2 4 rfl x (ssetRelativeToAbsoluteCohomology P 2 y) =
      ssetRelativeCohomologyCup P 2 2 4 rfl y (ssetRelativeToAbsoluteCohomology P 2 x) := by
  obtain ⟨f, rfl⟩ := ssetRelativeCocycleClass_surjective P 2 x
  obtain ⟨g, rfl⟩ := ssetRelativeCocycleClass_surjective P 2 y
  rw [ssetRelativeToAbsoluteCohomology_class, ssetRelativeToAbsoluteCohomology_class,
    ssetRelativeCohomologyCup_class, ssetRelativeCohomologyCup_class]
  apply sub_eq_zero.mp
  rw [← map_sub]
  apply (ssetRelativeCocycleClass_eq_zero_iff_succ P 3 _).mpr
  let h : ssetRelativeCochains P 3 :=
    ⟨ssetCupCommCochainTwo f.val.val g.val.val,
      ssetCupCommCochainTwo_pullback_eq_zero_left P.hom f.val.val g.val.val f.val.property⟩
  refine ⟨h, ?_⟩
  apply Subtype.ext
  change ssetCoboundary P.right 3 (ssetCupCommCochainTwo f.val.val g.val.val) =
    ssetCupTo 4 rfl f.val.val g.val.val - ssetCupTo 4 rfl g.val.val f.val.val
  exact ssetCupCommCochainTwo_coboundary f.val.val g.val.val
    (congrArg Subtype.val f.property) (congrArg Subtype.val g.property)

end IndexTheory.DeRham
