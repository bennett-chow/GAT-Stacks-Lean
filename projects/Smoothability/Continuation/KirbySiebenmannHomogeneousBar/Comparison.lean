import Continuation.KirbySiebenmannHomogeneousBar.Action
import Continuation.KirbySiebenmannHomogeneousBar.Bar

/-! The original EH/H → EG/H → EG/G and its correspondence with the actual diagonal bars. -/
noncomputable section
open CategoryTheory Opposite
namespace Smoothability.TopologicalHomeomorphismFamily
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private abbrev G (n : SimplexCategory) :=
  TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F

/-- Forget the proof of PL regularity in every homogeneous tuple entry. The common
right multiplier stays in PL after inclusion, so this gives the original EH/H → EG/H. -/
def homogeneousPLFamilyOrbitInclusion :
    homogeneousFullOrbits (plSimplicial F) ⟶ topHomogeneousPLOrbits F where
  app n := ↾fun q => Quotient.liftOn' q
    (fun a : Fin (n.unop.len + 1) → simplexPLSubgroup F n.unop =>
    QuotientGroup.mk (s := homogeneousRightSubgroup n.unop.len (simplexPLSubgroup F n.unop))
      (fun i => (a i).val)) (fun a b h => by
        obtain ⟨g, _, hg⟩ :=
          (homogeneous_orbit_eq_iff n.unop.len (⊤ : Subgroup (simplexPLSubgroup F n.unop)) a b).mp
            (Quotient.sound' h)
        apply (homogeneous_orbit_eq_iff _ _ _ _).mpr
        exact ⟨g.val, g.property, fun i => congrArg Subtype.val (hg i)⟩)
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    rfl

/-- The original EG/PL → EG/TOP orbit map sends the same tuple to its coarser left coset. -/
def homogeneousOrbitForget : topHomogeneousPLOrbits F ⟶ homogeneousFullOrbits (simplicial F) where
  app n := ↾(Subgroup.quotientMapOfLE
    (show homogeneousRightSubgroup n.unop.len (simplexPLSubgroup F n.unop) ≤
      homogeneousRightSubgroup n.unop.len (⊤ : Subgroup (G F n.unop)) from
        Subgroup.map_mono le_top))
  naturality := by
    intro n m f
    apply ConcreteCategory.hom_ext
    intro q
    refine QuotientGroup.induction_on q fun a => ?_
    rfl

/-- Under the natural orbit identifications the original PL inclusion into the
coset-action diagonal bar is the homogeneous EH/H → EG/H map. -/
theorem homogeneousPLFamilyOrbitInclusion_square :
    homogeneousPLFamilyOrbitInclusion F ≫ (homogeneousPLOrbitIsoActionBar F).hom =
      (homogeneousOrbitIsoBar (plSimplicial F)).hom ≫ plBarToActionBar F := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro q
  refine QuotientGroup.induction_on q fun a => ?_
  apply cosetActionFunctor_ext
  · intro i
    change QuotientGroup.mk (s := simplexPLSubgroup F n.unop) (a i).val = QuotientGroup.mk 1
    apply QuotientGroup.eq.mpr
    simpa only [mul_one, Subgroup.inv_mem_iff] using (a i).property
  · intro _ _ _
    rfl

/-- Forgetting the initial coset is exactly the homogeneous EG/PL → EG/TOP map;
composition therefore recovers the original PL-to-TOP bar comparison. -/
theorem homogeneousOrbitForget_projection :
    homogeneousOrbitForget F ≫ (homogeneousOrbitIsoBar (simplicial F)).hom =
      (homogeneousPLOrbitIsoActionBar F).hom ≫ actionBarProjection F := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro q
  refine QuotientGroup.induction_on q fun a => ?_
  exact CategoryTheory.Functor.ext (fun _ => rfl)

end Smoothability.TopologicalHomeomorphismFamily
