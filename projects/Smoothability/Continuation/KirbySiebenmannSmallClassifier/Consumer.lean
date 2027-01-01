import Continuation.KirbySiebenmannSmallClassifier.All

/-! The ordinary H⁴ pullback vanishes whenever its genuine subordinate pullback vanishes. -/
noncomputable section
open CategoryTheory TopologicalSpace Smoothability Smoothability.TopologicalHomeomorphismFamily
local notation "R₂" => ModuleCat.of (ZMod 2) (ZMod 2)

example {M : TopCat.{0}} (V : M → Opens M) (hV : ∀ x, x ∈ V x)
    {E : Type} [NormedAddCommGroup E] (f : vertexSmallSingularSet V ⟶ topBar E)
    (b : (SSet.toTop.obj (topBar E)).singularCohomology R₂ (ZMod 2) R₂ 4) :
    vertexClassifierPullback V hV 4 f b = 0 ↔
      simplexModTwoPullback (f ≫ sSetTopAdj.unit.app (topBar E)) 4 b = 0 := by
  let e := vertexSmallRestrictionIso V hV 4
  have hb : e.hom (vertexClassifierPullback V hV 4 f b) =
      simplexModTwoPullback (f ≫ sSetTopAdj.unit.app (topBar E)) 4 b := by
    change (vertexSmallRestrictionIso V hV 4).hom _ = _
    rw [vertexSmallRestrictionIso_hom, ← ConcreteCategory.comp_apply,
      vertexClassifierPullback_restrict]
  constructor
  · intro h
    rw [← hb, h, map_zero]
  · intro h
    exact (ConcreteCategory.bijective_of_isIso e.hom).1
      (hb.trans (h.trans (map_zero e.hom.hom).symm))
