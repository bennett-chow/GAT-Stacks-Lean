import Continuation.KirbySiebenmannActionGroupoid.Stabilizer
import Continuation.KirbySiebenmannClassifyingPair.Bar

/-! The actual simplicial diagram of action groupoids of TOP on its jointly PL left cosets. -/
noncomputable section
open CategoryTheory Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily

variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The objects are the actual cosets in degree n. An arrow has its original TOP
family as label and sends its source coset to its target by the left action. -/
abbrev topPLActionCategory (n : SimplexCategory) :=
  ActionCategory (TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F) (topPLCosets F n)

private theorem pullback_smul_coset {m n : SimplexCategory} (f : m ⟶ n)
    (g : TopologicalHomeomorphismFamily (SimplexCategory.toTop₀.obj n) F) (x : topPLCosets F n) :
    (topPLCosetSSet F).map f.op (g • x) =
      (pullback (SimplexCategory.toTop₀.map f).hom g) •
        (show topPLCosets F m from (topPLCosetSSet F).map f.op x) := by
  refine QuotientGroup.induction_on x fun q => ?_
  exact congrArg (QuotientGroup.mk (s := simplexPLSubgroup F m))
    ((pullback (SimplexCategory.toTop₀.map f).hom).map_mul g q)

private def actionPullback {m n : SimplexCategory} (f : m ⟶ n) :
    topPLActionCategory F n ⥤ topPLActionCategory F m where
  obj x := ActionCategory.objEquiv _ _ ((topPLCosetSSet F).map f.op x.back)
  map {x _} a := Functor.Elements.homMk (pullback (SimplexCategory.toTop₀.map f).hom a.hom)
    ((pullback_smul_coset F f a.hom x.back).symm.trans
      (congrArg ((topPLCosetSSet F).map f.op) a.map_val))
  map_id _ := Functor.Elements.hom_ext ((pullback (SimplexCategory.toTop₀.map f).hom).map_one)
  map_comp a b := Functor.Elements.hom_ext
    ((pullback (SimplexCategory.toTop₀.map f).hom).map_mul b.hom a.hom)

private theorem action_eqToHom_label {G X : Type*} [Group G] [MulAction G X]
    {x y : ActionCategory G X} (h : x = y) : (eqToHom h).hom = (1 : G) := by
  subst y
  rfl

/-- Functors into the action groupoid coincide when their cosets and all TOP labels agree. -/
theorem cosetActionFunctor_ext {C G X : Type*} [Category* C] [Group G] [MulAction G X]
    {s t : C ⥤ ActionCategory G X} (ho : ∀ x, (s.obj x).back = (t.obj x).back)
    (hm : ∀ x y (a : x ⟶ y), (s.map a).hom = (t.map a).hom) : s = t := by
  refine CategoryTheory.Functor.ext
    (fun x => (ActionCategory.objEquiv G X).symm.injective (ho x)) ?_
  intro x y a
  apply Functor.Elements.hom_ext
  simp only [ActionCategory.comp_hom, action_eqToHom_label, one_mul, mul_one]
  exact hm x y a

/-- Every simplex operator acts on cosets by original pullback and on arrows by
pullback of their genuine TOP labels. -/
def topPLActionDiagram : SimplicialObject Cat.{0, 0} where
  obj n := Cat.of (topPLActionCategory F n.unop)
  map f := (actionPullback F f.unop).toCatHom
  map_id n := by
    apply Cat.Hom.ext
    apply cosetActionFunctor_ext
    · intro x
      exact ConcreteCategory.congr_hom ((topPLCosetSSet F).map_id n) x.back
    · intro _ _ a
      exact congrArg (fun h : (simplicial F).obj n ⟶ (simplicial F).obj n => h a.hom)
        ((simplicial F).map_id n)
  map_comp f g := by
    apply Cat.Hom.ext
    apply cosetActionFunctor_ext
    · intro x
      exact ConcreteCategory.congr_hom ((topPLCosetSSet F).map_comp f g) x.back
    · intro _ _ a
      exact congrArg (fun h : (simplicial F).obj _ ⟶ (simplicial F).obj _ => h a.hom)
        ((simplicial F).map_comp f g)

/-- The degreewise equivalence at the distinguished coset commutes with true
simplicial operators. Its source is the diagram whose diagonal nerve is the original PL bar. -/
def plToActionDiagram :
    plSimplicial F ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat ⟶ topPLActionDiagram F where
  app n := (cosetStabilizerFunctor (simplexPLSubgroup F n.unop)).toCatHom
  naturality := by
    intro n m f
    apply Cat.Hom.ext
    apply cosetActionFunctor_ext
    · intro _
      exact (congrArg (QuotientGroup.mk (s := simplexPLSubgroup F m.unop))
        ((pullback (F := F) (SimplexCategory.toTop₀.map f.unop).hom).map_one)).symm
    · intro _ _ _
      rfl

/-- Forgetting the original coset does not change the original group element labelling
any arrow. The target diagram is the one used by the original TOP diagonal bar. -/
def actionDiagramProjection :
    topPLActionDiagram F ⟶ simplicial F ⋙ forget₂ GrpCat MonCat ⋙ MonCat.toCat where
  app n := (ActionCategory.π _ (topPLCosets F n.unop)).toCatHom
  naturality := by
    intro _ _ _
    apply Cat.Hom.ext
    rfl

/-- In every internal simplicial degree, these actual functors recover the original inclusion. -/
theorem plToActionDiagram_projection :
    plToActionDiagram F ≫ actionDiagramProjection F =
      Functor.whiskerRight (plSimplicialInclusion F) (forget₂ GrpCat MonCat ⋙ MonCat.toCat) := by
  apply NatTrans.ext
  funext n
  apply Cat.Hom.ext
  exact cosetStabilizerFunctor_comp_projection (simplexPLSubgroup F n.unop)

end Smoothability.TopologicalHomeomorphismFamily
