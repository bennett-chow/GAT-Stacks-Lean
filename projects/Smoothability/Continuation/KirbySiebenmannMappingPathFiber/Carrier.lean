import Continuation.KirbySiebenmannMappingPathFiber.Space
import Continuation.KirbySiebenmannBarFiberFibration.Fibration
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-! The original coset simplicial set is exactly the equalizer fiber of its action projection. -/
noncomputable section
open CategoryTheory Limits SSet Opposite
open scoped Simplicial
namespace Smoothability.SimplicialPathFiber
universe u
variable {Q E B : SSet.{u}} (g : Q ⟶ E) (p : E ⟶ B) (b : B _⦋0⦌)
  (h : (Subcomplex.ofSimplex b).preimage p = Subcomplex.range g)

include h in
private theorem range_condition (n : SimplexCategoryᵒᵖ) (x : E.obj n) :
    p.app n x = B.map (n.unop.const _ 0).op b ↔ ∃ q, g.app n q = x := by
  have he := congrArg (fun A : E.Subcomplex => x ∈ A.obj n) h
  change (p.app n x ∈ (Subcomplex.ofSimplex b).obj n) = (∃ q, g.app n q = x) at he
  rw [← he, Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · intro hx
    exact ⟨_, hx.symm⟩
  · rintro ⟨f, hf⟩
    have ef : f = n.unop.const _ 0 := Subsingleton.elim _ _
    exact hf.symm.trans (congrArg (fun j => B.map j.op b) ef)

include h in
private theorem range_projection : g ≫ p = SSet.const b := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro q
  exact (range_condition g p b h n _).mpr ⟨q, rfl⟩

include h in
/-- A degreewise injective simplicial map whose image is the original vertex
fiber is isomorphic to the actual equalizer, through that very map. -/
def strictFiberIsoOfRange (hg : ∀ n, Function.Injective (g.app n)) : Q ≅ strictFiber p b := by
  let i : Q ⟶ strictFiber p b := equalizer.lift g
    ((range_projection g p b h).trans (SSet.comp_const g b).symm)
  let e := equalizer.ι p (SSet.const b)
  have hi : i ≫ e = g := equalizer.lift_ι _ _
  have hb (n : SimplexCategoryᵒᵖ) : Function.Bijective (i.app n) := by
    constructor
    · intro x y hxy
      apply hg n
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hi n) x).symm.trans
        ((congrArg (e.app n) hxy).trans (ConcreteCategory.congr_hom (NatTrans.congr_app hi n) y))
    · intro y
      have he := ConcreteCategory.congr_hom
        (NatTrans.congr_app (equalizer.condition p (SSet.const b)) n) y
      obtain ⟨q, hq⟩ := (range_condition g p b h n (e.app n y)).mp he
      refine ⟨q, (CategoryTheory.mono_iff_injective (e.app n)).mp inferInstance ?_⟩
      exact (ConcreteCategory.congr_hom (NatTrans.congr_app hi n) q).trans hq
  have (n : SimplexCategoryᵒᵖ) : IsIso (i.app n) :=
    (CategoryTheory.isIso_iff_bijective _).mpr (hb n)
  have : IsIso i := NatIso.isIso_of_isIso_app i
  exact asIso i

theorem strictFiberIsoOfRange_hom_ι (hg : ∀ n, Function.Injective (g.app n)) :
    (strictFiberIsoOfRange g p b h hg).hom ≫ equalizer.ι _ _ = g := equalizer.lift_ι _ _

end Smoothability.SimplicialPathFiber
namespace Smoothability.TopologicalHomeomorphismFamily
open SimplicialPathFiber
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The equalizer fiber of the original TOP action projection is the same
simplicial coset space, with its existing coset-to-action map into the total space. -/
def actionCosetStrictFiberIso :
    topPLCosetSSet F ≅ strictFiber (actionBarProjection F) (topBarBaseVertex F) :=
  strictFiberIsoOfRange _ _ _ (actionBar_identityFiber_eq_range F)
    (fun n => cosetToActionBar_injective F n.unop)

theorem actionCosetStrictFiberIso_hom_ι : (actionCosetStrictFiberIso F).hom ≫ equalizer.ι _ _ =
    cosetToActionBar F :=
  strictFiberIsoOfRange_hom_ι _ _ _ _ _

end Smoothability.TopologicalHomeomorphismFamily
