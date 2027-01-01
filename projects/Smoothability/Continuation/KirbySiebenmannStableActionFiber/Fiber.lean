import Continuation.KirbySiebenmannStableActionFiber.Representatives
import Continuation.KirbySiebenmannStableActionFiber.Fibration
import Continuation.KirbySiebenmannMappingPathFiber.Deformation

/-! The original stable cosets and the mapping-path fiber of the stable action projection. -/
noncomputable section
open CategoryTheory Limits SSet Opposite
open scoped Simplicial
namespace Smoothability.TopologicalHomeomorphismFamily
open SimplicialPathFiber
variable (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem stable_coset_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((stableCosetToActionBar F).app n) := by
  let C := topPLCosetTower F
  let A := actionBarTower F
  let g := cosetToActionTower F
  let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj n
  have hc := isColimitOfPreserves ev (colimit.isColimit C)
  have ha := isColimitOfPreserves ev (colimit.isColimit A)
  intro x y hxy
  obtain ⟨k, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc x
  obtain ⟨l, b, rfl⟩ := Types.jointly_surjective_of_isColimit hc y
  have he (j : ℕ) (q : (C.obj j).obj n) :
      (stableCosetToActionBar F).app n ((colimit.ι C j).app n q) =
        (colimit.ι A j).app n ((g.app j).app n q) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap g j) n) q
  obtain ⟨m, u, v, hm⟩ := (Types.FilteredColimit.isColimit_eq_iff _ ha).mp
    ((he k a).symm.trans (hxy.trans (he l b)))
  apply (Types.FilteredColimit.isColimit_eq_iff _ hc).mpr
  refine ⟨m, u, v, cosetToActionBar_injective (realAxisModel F m) n.unop ?_⟩
  have hu := ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality u) n) a
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app (g.naturality v) n) b
  exact hu.trans (hm.trans hv.symm)

/-- On the original stable action bar the preimage of its TOP vertex is exactly the
image of the fixed-real-axis colimit of the original cosets. -/
theorem stableAction_identityFiber_eq_range :
    (Subcomplex.ofSimplex (stableTopBarBaseVertex F)).preimage (stableActionBarProjection F) =
      Subcomplex.range (stableCosetToActionBar F) := by
  let A := actionBarTower F
  let C := topPLCosetTower F
  let g := cosetToActionTower F
  let b := stableTopBarBaseVertex F
  ext n x
  let ev := (evaluation SimplexCategoryᵒᵖ (Type _)).obj n
  have ha := isColimitOfPreserves ev (colimit.isColimit A)
  have hc := isColimitOfPreserves ev (colimit.isColimit C)
  have hstage (l : ℕ) (q : (C.obj l).obj n) :
      (stableCosetToActionBar F).app n ((colimit.ι C l).app n q) =
        (colimit.ι A l).app n ((g.app l).app n q) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (ι_colimMap g l) n) q
  change (stableActionBarProjection F).app n x ∈ (Subcomplex.ofSimplex b).obj n ↔
    ∃ q, (stableCosetToActionBar F).app n q = x
  rw [Subcomplex.mem_ofSimplex_obj_iff]
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨k, a, rfl⟩ := Types.jointly_surjective_of_isColimit ha x
    have hdeg := hf.symm.trans (congrArg (fun v => (stableTopBar F).map v.op b)
      (Subsingleton.elim f (n.unop.const _ 0)))
    obtain ⟨l, u, q, hq⟩ := (stableAction_stage_fiber_iff F k n a).mp hdeg
    refine ⟨(colimit.ι C l).app n q, (hstage l q).trans ?_⟩
    exact (congrArg ((colimit.ι A l).app n) hq).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app (colimit.w A u) n) a)
  · rintro ⟨q, rfl⟩
    obtain ⟨k, a, rfl⟩ := Types.jointly_surjective_of_isColimit hc q
    refine ⟨n.unop.const _ 0, Eq.symm ?_⟩
    have he := (stableAction_stage_fiber_iff F k n ((g.app k).app n a)).mpr
      ⟨k, 𝟙 k, a, by rw [A.map_id]; rfl⟩
    exact (congrArg ((stableActionBarProjection F).app n) (hstage k a)).trans he

/-- The actual stable coset simplicial set is the equalizer fiber via the ordinary
finite coset embeddings and their fixed-real-axis colimit. -/
def stableActionCosetStrictFiberIso :
    stableTopPLCosetSSet F ≅ strictFiber (stableActionBarProjection F) (stableTopBarBaseVertex F) :=
  strictFiberIsoOfRange _ _ _ (stableAction_identityFiber_eq_range F) (stable_coset_injective F)

theorem stableActionCosetStrictFiberIso_hom_ι :
    (stableActionCosetStrictFiberIso F).hom ≫ equalizer.ι _ _ = stableCosetToActionBar F :=
  strictFiberIsoOfRange_hom_ι _ _ _ _ _

/-- The canonical strict-to-path comparison for the actual stable action projection
is a simplicial homotopy equivalence in both directions. -/
theorem stableAction_strictToPath_homotopyEquivalence :
    let p := stableActionBarProjection F
    let b := stableTopBarBaseVertex F
    ∃ r : mappingPathFiber p b ⟶ strictFiber p b,
      Nonempty (SSet.Homotopy (𝟙 _) (strictToPath p b ≫ r)) ∧
      Nonempty (SSet.Homotopy (𝟙 _) (r ≫ strictToPath p b)) :=
  strictToPath_homotopyEquivalence _ _ (stableActionBarProjection_fibration F)

end Smoothability.TopologicalHomeomorphismFamily
